/* Null Mail — a small private mailbox that lives in this browser.
   There is no server and no email delivery here. The mailbox is saved with
   AES-GCM using a key derived from the user's passcode. */
(function () {
  'use strict';

  var VAULT_KEY = 'nullmail.vault.v1';
  var DOMAIN = 'null.com';
  var MAX_ACCOUNTS = 5;
  var KEY_ITERATIONS = 180000;
  var enc = new TextEncoder();
  var dec = new TextDecoder();

  var $ = function (sel, root) { return (root || document).querySelector(sel); };
  var $$ = function (sel, root) { return Array.prototype.slice.call((root || document).querySelectorAll(sel)); };

  var state = {
    vault: null,
    key: null,
    salt: null,
    iterations: KEY_ITERATIONS,
    folder: 'inbox',
    messageId: null,
    search: '',
    shownImages: new Set(),
    saveChain: Promise.resolve(),
    busy: false
  };

  var toastTimer = 0;
  var cryptoReady = !!(window.crypto && window.crypto.subtle && window.crypto.getRandomValues);

  /* --------------------------------------------------------------- utilities */
  function escapeHtml(value) {
    return String(value == null ? '' : value).replace(/[&<>"']/g, function (ch) {
      return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[ch];
    });
  }

  function uid() {
    if (window.crypto && typeof window.crypto.randomUUID === 'function') return window.crypto.randomUUID();
    return 'm-' + Date.now().toString(36) + '-' + Math.random().toString(36).slice(2, 10);
  }

  function toB64(buffer) {
    var bytes = buffer instanceof Uint8Array ? buffer : new Uint8Array(buffer);
    var out = '';
    for (var i = 0; i < bytes.length; i += 0x8000) {
      out += String.fromCharCode.apply(null, bytes.subarray(i, i + 0x8000));
    }
    return btoa(out);
  }

  function fromB64(value) {
    var binary = atob(value);
    var bytes = new Uint8Array(binary.length);
    for (var i = 0; i < binary.length; i++) bytes[i] = binary.charCodeAt(i);
    return bytes;
  }

  function randomBytes(length) {
    return window.crypto.getRandomValues(new Uint8Array(length));
  }

  function initials(name) {
    var parts = String(name || '?').trim().split(/\s+/).filter(Boolean);
    var letters = parts.slice(0, 2).map(function (part) { return part.charAt(0); }).join('');
    return (letters || '?').toUpperCase();
  }

  function sameDay(a, b) {
    return a.getFullYear() === b.getFullYear() && a.getMonth() === b.getMonth() && a.getDate() === b.getDate();
  }

  function shortDate(iso) {
    var date = new Date(iso);
    if (isNaN(date.getTime())) return '';
    var now = new Date();
    if (sameDay(date, now)) return date.toLocaleTimeString([], { hour: 'numeric', minute: '2-digit' });
    if (date.getFullYear() === now.getFullYear()) return date.toLocaleDateString([], { month: 'short', day: 'numeric' });
    return date.toLocaleDateString([], { month: 'short', day: 'numeric', year: 'numeric' });
  }

  function fullDate(iso) {
    var date = new Date(iso);
    if (isNaN(date.getTime())) return '';
    return date.toLocaleString([], { weekday: 'short', month: 'short', day: 'numeric', hour: 'numeric', minute: '2-digit' });
  }

  function showToast(message) {
    var toast = $('#toast');
    if (!toast) return;
    toast.textContent = message;
    toast.hidden = false;
    window.clearTimeout(toastTimer);
    toastTimer = window.setTimeout(function () { toast.hidden = true; }, 3600);
  }

  function setError(id, message) {
    var el = $(id);
    if (el) el.textContent = message || '';
  }

  function setBusy(button, busy, busyText, normalText) {
    if (!button) return;
    button.disabled = busy;
    var span = button.querySelector('span');
    if (span) span.textContent = busy ? (busyText || 'Working…') : (normalText || span.textContent);
  }

  function cleanLocal(value) {
    var raw = String(value == null ? '' : value).trim().toLowerCase();
    if (raw.indexOf('@') !== -1) raw = raw.split('@')[0];
    return raw.replace(/[^a-z0-9._-]/g, '').replace(/^[._-]+|[._-]+$/g, '');
  }

  function validLocal(local) {
    return local.length >= 2 && local.length <= 24 &&
      /^[a-z0-9][a-z0-9._-]*$/.test(local) &&
      !/[._-]$/.test(local) &&
      local.indexOf('..') === -1;
  }

  function validEmail(value) {
    return /^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(String(value || '').trim());
  }

  function safeImageSrc(value) {
    var src = String(value || '');
    if (/^assets\/[a-z0-9._/-]+$/i.test(src)) return src;
    if (/^data:image\//i.test(src)) return src;
    return '';
  }

  /* --------------------------------------------------------------- encryption */
  async function deriveKey(passphrase, salt, iterations) {
    var material = await window.crypto.subtle.importKey(
      'raw', enc.encode(passphrase), 'PBKDF2', false, ['deriveKey']
    );
    return window.crypto.subtle.deriveKey(
      { name: 'PBKDF2', salt: salt, iterations: iterations || KEY_ITERATIONS, hash: 'SHA-256' },
      material,
      { name: 'AES-GCM', length: 256 },
      false,
      ['encrypt', 'decrypt']
    );
  }

  async function encryptVault(vault, key, salt, iterations) {
    var iv = randomBytes(12);
    var cipher = await window.crypto.subtle.encrypt(
      { name: 'AES-GCM', iv: iv },
      key,
      enc.encode(JSON.stringify(vault))
    );
    return {
      v: 1,
      kdf: 'PBKDF2-SHA256',
      iterations: iterations || KEY_ITERATIONS,
      salt: toB64(salt),
      iv: toB64(iv),
      data: toB64(new Uint8Array(cipher))
    };
  }

  async function decryptVault(record, key) {
    var plain = await window.crypto.subtle.decrypt(
      { name: 'AES-GCM', iv: fromB64(record.iv) },
      key,
      fromB64(record.data)
    );
    return JSON.parse(dec.decode(new Uint8Array(plain)));
  }

  function readRecord() {
    try {
      var raw = window.localStorage.getItem(VAULT_KEY);
      if (!raw) return null;
      var record = JSON.parse(raw);
      if (!record || !record.data || !record.salt || !record.iv) return null;
      return record;
    } catch (error) {
      return null;
    }
  }

  async function persistVault(vault, key, salt, iterations) {
    var record = await encryptVault(vault, key, salt, iterations);
    window.localStorage.setItem(VAULT_KEY, JSON.stringify(record));
    return record;
  }

  function queueSave() {
    if (!state.vault || !state.key || !state.salt) return Promise.resolve();
    var vault = state.vault;
    var key = state.key;
    var salt = state.salt;
    state.saveChain = state.saveChain.then(async function () {
      try {
        await persistVault(vault, key, salt, state.iterations);
      } catch (error) {
        showToast('This browser could not save the mailbox. Check that site storage is allowed.');
      }
    });
    return state.saveChain;
  }

  async function flushSave() {
    try { await state.saveChain; } catch (error) { /* already surfaced */ }
  }

  /* --------------------------------------------------------------- mailbox data */
  function makeMessage(options) {
    var data = options || {};
    return {
      id: uid(),
      folder: data.folder || 'inbox',
      fromName: data.fromName || 'Null Mail',
      fromAddress: data.fromAddress || ('hello@' + DOMAIN),
      to: data.to || '',
      subject: data.subject || '(no subject)',
      text: data.text || '',
      image: data.image || null,
      read: !!data.read,
      starred: false,
      date: data.date || new Date().toISOString()
    };
  }

  function makeAccount(localPart) {
    var address = localPart + '@' + DOMAIN;
    var now = Date.now();
    var welcome = makeMessage({
      folder: 'inbox',
      fromName: 'Null Mail',
      fromAddress: 'hello@' + DOMAIN,
      to: address,
      subject: 'Your private inbox is ready',
      text: 'Welcome to Null Mail.\n\nThis address is yours. Your passcode locks the mailbox on this device, and nothing here is used for ads or tracking.\n\nA few things to know:\n\n• Images stay hidden until you choose to show them, so a sender cannot tell when you opened a message.\n• You can keep up to five addresses open at once.\n• This is a local demo mailbox. Mail stays in this browser.\n\nTake your time. It is quiet here.',
      date: new Date(now - 1000 * 60 * 5).toISOString()
    });
    var photo = makeMessage({
      folder: 'inbox',
      fromName: 'Field Notes',
      fromAddress: 'notes@' + DOMAIN,
      to: address,
      subject: 'A quieter morning',
      text: 'Some mail is better without the noise.\n\nThis little note came with a photo. Null Mail keeps pictures behind a shield until you ask for them, because an image can quietly tell a sender that you opened their message.\n\nWhen you are ready, show the image below. Nothing is requested until you do.',
      image: { src: 'assets/demo-photo.svg', alt: 'A quiet mountain lake at sunrise with pine trees' },
      date: new Date(now - 1000 * 60 * 41).toISOString()
    });
    var sent = makeMessage({
      folder: 'sent',
      fromName: 'Me',
      fromAddress: address,
      to: 'friend@example.com',
      subject: 'Hello from Null Mail',
      text: 'Just trying out my new private address.\n\nMore soon.',
      read: true,
      date: new Date(now - 1000 * 60 * 60 * 20).toISOString()
    });
    return {
      id: uid(),
      localPart: localPart,
      address: address,
      createdAt: new Date().toISOString(),
      messages: [welcome, photo, sent]
    };
  }

  function normalizeVault(vault) {
    if (!vault || !Array.isArray(vault.accounts)) throw new Error('bad vault');
    var accounts = vault.accounts.filter(function (account) {
      return account && typeof account === 'object' && account.id && account.address && Array.isArray(account.messages);
    }).slice(0, MAX_ACCOUNTS);
    if (!accounts.length) throw new Error('empty vault');
    accounts.forEach(function (account) {
      if (!account.localPart) account.localPart = String(account.address).split('@')[0];
      account.messages.forEach(function (message) {
        if (!message.id) message.id = uid();
        if (!message.folder) message.folder = 'inbox';
        if (!message.date) message.date = new Date().toISOString();
        message.read = !!message.read;
        message.starred = !!message.starred;
      });
    });
    if (!accounts.some(function (account) { return account.id === vault.activeId; })) {
      vault.activeId = accounts[0].id;
    }
    vault.accounts = accounts;
    return vault;
  }

  function activeAccount() {
    if (!state.vault || !state.vault.accounts.length) return null;
    var found = state.vault.accounts.filter(function (account) { return account.id === state.vault.activeId; })[0];
    return found || state.vault.accounts[0];
  }

  function activeMessage() {
    var account = activeAccount();
    if (!account || !state.messageId) return null;
    return account.messages.filter(function (message) { return message.id === state.messageId; })[0] || null;
  }

  function unreadCount(account) {
    if (!account) return 0;
    return account.messages.filter(function (message) {
      return message.folder === 'inbox' && !message.read;
    }).length;
  }

  function folderMessages(account, folder) {
    if (!account) return [];
    var query = state.search.trim().toLowerCase();
    return account.messages.filter(function (message) {
      if (message.folder !== folder) return false;
      if (!query) return true;
      return [message.fromName, message.fromAddress, message.to, message.subject, message.text]
        .join(' ').toLowerCase().indexOf(query) !== -1;
    }).sort(function (a, b) {
      return new Date(b.date).getTime() - new Date(a.date).getTime();
    });
  }

  /* --------------------------------------------------------------- auth screens */
  function setAuthCopy(kicker, title, sub) {
    $('#auth-kicker').textContent = kicker;
    $('#auth-title').textContent = title;
    $('#auth-sub').textContent = sub;
  }

  function showCreate() {
    $('#auth-view').hidden = false;
    $('#app-view').hidden = true;
    $('#create-form').hidden = false;
    $('#unlock-form').hidden = true;
    setAuthCopy(
      'YOUR PRIVATE MAILBOX',
      'Create your private inbox',
      'Choose an address and a passcode. Your mail is encrypted in this browser before it is saved.'
    );
    setError('#create-error', '');
    setError('#unlock-error', '');
    document.title = 'Null Mail — Private email, free forever';
  }

  function showUnlock(message) {
    $('#auth-view').hidden = false;
    $('#app-view').hidden = true;
    $('#create-form').hidden = true;
    $('#unlock-form').hidden = false;
    $('#unlock-address').hidden = false;
    setAuthCopy(
      'WELCOME BACK',
      'Unlock your mailbox',
      message || 'Your mailbox is encrypted in this browser. Enter your passcode to open it.'
    );
    setError('#unlock-error', '');
    setError('#create-error', '');
    document.title = 'Unlock — Null Mail';
    window.setTimeout(function () {
      var input = $('#unlock-pass');
      if (input) input.focus();
    }, 60);
  }

  function showApp() {
    var account = activeAccount();
    if (!account) {
      showCreate();
      return;
    }
    $('#auth-view').hidden = true;
    $('#app-view').hidden = false;
    $('#app-view').classList.remove('reader-open');
    state.folder = 'inbox';
    state.messageId = null;
    state.search = '';
    state.shownImages.clear();
    var search = $('#search');
    if (search) search.value = '';
    document.title = 'Inbox — Null Mail';
    render();
    window.scrollTo(0, 0);
  }

  function openMailbox(vault, key, salt, iterations) {
    state.vault = vault;
    state.key = key;
    state.salt = salt;
    state.iterations = iterations || KEY_ITERATIONS;
    showApp();
  }

  /* --------------------------------------------------------------- auth actions */
  async function handleCreate(event) {
    event.preventDefault();
    if (state.busy) return;
    var local = cleanLocal($('#create-local').value);
    var pass = $('#create-pass').value;
    var pass2 = $('#create-pass2').value;
    setError('#create-error', '');
    if (!cryptoReady) {
      setError('#create-error', 'This browser cannot create the encrypted mailbox. Please use a current browser.');
      return;
    }
    if (!local) {
      setError('#create-error', 'Choose a name for your first address.');
      $('#create-local').focus();
      return;
    }
    if (!validLocal(local)) {
      setError('#create-error', 'Use 2–24 letters, numbers, dots or dashes for the address name.');
      $('#create-local').focus();
      return;
    }
    if (pass.length < 6) {
      setError('#create-error', 'Use at least 6 characters for your passcode.');
      $('#create-pass').focus();
      return;
    }
    if (pass !== pass2) {
      setError('#create-error', 'The two passcodes do not match.');
      $('#create-pass2').focus();
      return;
    }

    var button = $('#create-form button[type="submit"]');
    state.busy = true;
    setBusy(button, true, 'Creating your inbox…');
    try {
      var salt = randomBytes(16);
      var key = await deriveKey(pass, salt);
      var account = makeAccount(local);
      var vault = { version: 1, accounts: [account], activeId: account.id, createdAt: new Date().toISOString() };
      await persistVault(vault, key, salt);
      state.busy = false;
      $('#create-form').reset();
      $('#create-local').value = 'you';
      openMailbox(vault, key, salt, KEY_ITERATIONS);
    } catch (error) {
      state.busy = false;
      setError('#create-error', 'The mailbox could not be created. Allow site storage in this browser and try again.');
    } finally {
      setBusy(button, false, 'Creating your inbox…', 'Create my private inbox');
    }
  }

  async function handleUnlock(event) {
    event.preventDefault();
    if (state.busy) return;
    var pass = $('#unlock-pass').value;
    setError('#unlock-error', '');
    if (!cryptoReady) {
      setError('#unlock-error', 'This browser cannot unlock the encrypted mailbox. Please use a current browser.');
      return;
    }
    var record = readRecord();
    if (!record) {
      showCreate();
      setError('#create-error', 'No mailbox was found in this browser. Create a new one below.');
      return;
    }
    if (!pass) {
      setError('#unlock-error', 'Enter your passcode.');
      $('#unlock-pass').focus();
      return;
    }

    var button = $('#unlock-form button[type="submit"]');
    state.busy = true;
    setBusy(button, true, 'Unlocking…');
    try {
      var salt = fromB64(record.salt);
      var iterations = Number(record.iterations) || KEY_ITERATIONS;
      var key = await deriveKey(pass, salt, iterations);
      var vault = normalizeVault(await decryptVault(record, key));
      state.busy = false;
      $('#unlock-form').reset();
      openMailbox(vault, key, salt, iterations);
    } catch (error) {
      state.busy = false;
      setError('#unlock-error', 'That passcode did not unlock this mailbox. Try again.');
      $('#unlock-pass').select();
    } finally {
      setBusy(button, false, 'Unlocking…', 'Unlock my mailbox');
    }
  }

  /* --------------------------------------------------------------- rendering */
  function render() {
    var account = activeAccount();
    if (!account) return;
    $('#current-address').textContent = account.address;
    $('#address-count').textContent = state.vault.accounts.length + ' / ' + MAX_ACCOUNTS;
    $('#inbox-count').textContent = unreadCount(account);
    renderAccounts();
    renderFolder();
    renderList();
    renderReader();
    updateAddressButtons();
  }

  function renderAccounts() {
    var account = activeAccount();
    var list = $('#account-list');
    list.innerHTML = state.vault.accounts.map(function (item) {
      var active = account && item.id === account.id;
      var unread = unreadCount(item);
      return '<button type="button" class="account-chip' + (active ? ' active' : '') + '" data-account="' + escapeHtml(item.id) + '"' +
        (active ? ' aria-current="true"' : '') + ' title="' + escapeHtml(item.address) + '">' +
        '<span class="account-avatar">' + escapeHtml(item.localPart.charAt(0)) + '</span>' +
        '<span class="account-name">' + escapeHtml(item.localPart) + '</span>' +
        (unread ? '<span class="account-unread">' + unread + '</span>' : '') +
        '</button>';
    }).join('');
  }

  function renderFolder() {
    var account = activeAccount();
    var folder = state.folder;
    var titles = {
      inbox: ['PRIVATE INBOX', 'Inbox', 'Messages for this address.'],
      sent: ['SENT MAIL', 'Sent', 'Messages you have written.'],
      trash: ['RECENTLY DELETED', 'Trash', 'Messages you removed from a folder.']
    };
    var copy = titles[folder] || titles.inbox;
    $('#folder-kicker').textContent = copy[0];
    $('#folder-title').textContent = copy[1];
    $('#folder-sub').textContent = copy[2];
    $$('.folder-btn').forEach(function (button) {
      var selected = button.getAttribute('data-folder') === folder;
      button.classList.toggle('active', selected);
      if (selected) button.setAttribute('aria-current', 'page');
      else button.removeAttribute('aria-current');
    });
    var addressHint = $('#address-hint-text');
    if (addressHint && account) {
      addressHint.innerHTML = 'Your address: <strong>' + escapeHtml(account.address) + '</strong>';
    }
    var emptyTrash = $('#empty-trash');
    var trashCount = account ? account.messages.filter(function (message) { return message.folder === 'trash'; }).length : 0;
    if (emptyTrash) emptyTrash.hidden = !(folder === 'trash' && trashCount > 0);
  }

  function renderList() {
    var account = activeAccount();
    var list = $('#message-list');
    if (!account) { list.innerHTML = ''; return; }
    var messages = folderMessages(account, state.folder);
    if (!messages.length) {
      var emptyCopy = {
        inbox: ['No mail yet', state.search ? 'No messages match that search.' : 'New messages will appear here. Your welcome note is a good place to start.'],
        sent: ['Nothing sent yet', state.search ? 'No messages match that search.' : 'Messages you write will be kept here.'],
        trash: ['Trash is empty', state.search ? 'No messages match that search.' : 'Messages you delete will wait here until you empty the trash.']
      };
      var empty = emptyCopy[state.folder] || emptyCopy.inbox;
      var icon = state.folder === 'sent' ? '#i-send' : state.folder === 'trash' ? '#i-trash' : '#i-inbox';
      list.innerHTML = '<div class="empty-list"><div class="empty-icon"><svg class="icon"><use href="' + icon + '"/></svg></div>' +
        '<h2>' + escapeHtml(empty[0]) + '</h2><p>' + escapeHtml(empty[1]) + '</p></div>';
      return;
    }

    list.innerHTML = messages.map(function (message) {
      var isSent = message.folder === 'sent';
      var who = isSent ? 'To: ' + message.to : message.fromName;
      var avatarName = isSent ? String(message.to).split('@')[0] : message.fromName;
      var unread = message.folder === 'inbox' && !message.read;
      var selected = message.id === state.messageId;
      var snippet = String(message.text || '').replace(/\s+/g, ' ').trim().slice(0, 95);
      return '<button type="button" class="message-row' + (unread ? ' unread' : '') + (selected ? ' selected' : '') + '" data-message="' + escapeHtml(message.id) + '" aria-label="' + escapeHtml((unread ? 'Unread: ' : '') + message.subject) + '">' +
        '<span class="message-avatar">' + escapeHtml(initials(avatarName)) + '</span>' +
        '<span class="message-content">' +
          '<span class="message-top"><span class="message-from">' + escapeHtml(who) + '</span><span class="message-date">' + escapeHtml(shortDate(message.date)) + '</span></span>' +
          '<span class="message-subject">' + escapeHtml(message.subject) + '</span>' +
          '<span class="message-snippet">' + escapeHtml(snippet || 'No message text.') + '</span>' +
        '</span>' +
        '<span class="message-flags">' +
          (message.starred ? '<span class="star-mark"><svg class="icon"><use href="#i-star"/></svg></span>' : '') +
          (unread ? '<span class="unread-dot" aria-hidden="true"></span>' : '') +
        '</span>' +
      '</button>';
    }).join('');
  }

  function renderReader() {
    var account = activeAccount();
    var article = $('#reader-article');
    var empty = $('#reader-empty');
    var appView = $('#app-view');
    var message = activeMessage();
    if (!account || !message) {
      state.messageId = null;
      article.hidden = true;
      empty.hidden = false;
      appView.classList.remove('reader-open');
      return;
    }
    empty.hidden = true;
    article.hidden = false;
    appView.classList.add('reader-open');

    var isSent = message.folder === 'sent';
    var isTrash = message.folder === 'trash';
    var kicker = isTrash ? 'IN TRASH' : (isSent ? 'SENT MESSAGE' : 'MESSAGE');
    var fromWho = isSent ? 'Me' : message.fromName;
    var fromAddress = isSent ? message.fromAddress : message.fromAddress;
    var paragraphs = String(message.text || '').split(/\n{2,}/).filter(function (part) { return part.trim(); });
    if (!paragraphs.length) paragraphs = ['(No message text.)'];

    var imageHtml = '';
    if (message.image) {
      var src = safeImageSrc(message.image.src);
      if (src && state.shownImages.has(message.id)) {
        imageHtml = '<figure class="mail-image"><img src="' + escapeHtml(src) + '" alt="' + escapeHtml(message.image.alt || '') + '" loading="lazy" referrerpolicy="no-referrer"><figcaption>Images shown for this email.</figcaption></figure>';
      } else if (src) {
        imageHtml = '<div class="image-shield"><div class="image-shield-icon"><svg class="icon"><use href="#i-image-off"/></svg></div>' +
          '<div class="image-shield-copy"><strong>Images hidden</strong>' +
          '<p>This message contains a picture. Loading it could tell the sender when and where you opened this email.</p>' +
          '<button type="button" class="show-images-btn" data-show-images="' + escapeHtml(message.id) + '"><svg class="icon"><use href="#i-eye-off"/></svg> Show images</button>' +
          '</div></div>';
      }
    }

    article.innerHTML =
      '<button type="button" class="reader-back" data-close-reader><svg class="icon"><use href="#i-arrow"/></svg> Back to mail</button>' +
      '<div class="reader-top-row">' +
        '<div><div class="reader-kicker">' + escapeHtml(kicker) + '</div><h2 class="reader-subject">' + escapeHtml(message.subject) + '</h2></div>' +
        '<div class="reader-actions">' +
          '<button type="button" class="icon-btn' + (message.starred ? ' starred' : '') + '" data-star="' + escapeHtml(message.id) + '" title="' + (message.starred ? 'Unstar' : 'Star') + '" aria-label="' + (message.starred ? 'Unstar message' : 'Star message') + '"><svg class="icon"><use href="#i-star"/></svg></button>' +
          '<button type="button" class="icon-btn danger" data-delete="' + escapeHtml(message.id) + '" title="' + (isTrash ? 'Delete forever' : 'Move to trash') + '" aria-label="' + (isTrash ? 'Delete forever' : 'Move to trash') + '"><svg class="icon"><use href="#i-trash"/></svg></button>' +
        '</div>' +
      '</div>' +
      '<div class="reader-meta">' +
        '<div class="reader-avatar">' + escapeHtml(initials(fromWho)) + '</div>' +
        '<div class="reader-meta-text"><strong>' + escapeHtml(fromWho) + '</strong><span>' + escapeHtml(fromAddress) + ' · to ' + escapeHtml(message.to) + '</span></div>' +
        '<div class="reader-date"><span>' + escapeHtml(fullDate(message.date)) + '</span><span>' + (isSent ? 'Sent' : 'Received') + '</span></div>' +
      '</div>' +
      '<div class="reader-body">' + paragraphs.map(function (part) { return '<p>' + escapeHtml(part) + '</p>'; }).join('') + '</div>' +
      imageHtml +
      '<div class="reader-foot">' +
        '<button type="button" class="reader-reply" data-reply="' + escapeHtml(message.id) + '"><svg class="icon"><use href="#i-reply"/></svg> Reply</button>' +
        '<span class="reader-foot-note"><svg class="icon"><use href="#i-shield"/></svg> Pictures stay local until you ask.</span>' +
      '</div>';
  }

  function updateAddressButtons() {
    var atMax = state.vault && state.vault.accounts.length >= MAX_ACCOUNTS;
    ['#new-address-top', '#side-new-address', '#new-address-hint'].forEach(function (selector) {
      var button = $(selector);
      if (!button) return;
      button.disabled = !!atMax;
      button.title = atMax ? 'You can keep 5 addresses open at once.' : '';
    });
    var left = $('#new-address-left');
    if (left && state.vault) {
      left.textContent = state.vault.accounts.length + ' of ' + MAX_ACCOUNTS + ' addresses used.';
    }
  }

  /* --------------------------------------------------------------- actions */
  function openMessage(id) {
    var account = activeAccount();
    if (!account) return;
    var message = account.messages.filter(function (item) { return item.id === id; })[0];
    if (!message) return;
    if (message.folder === 'inbox' && !message.read) {
      message.read = true;
      queueSave();
    }
    state.messageId = id;
    renderList();
    renderReader();
    var reader = $('#reader');
    if (reader) reader.scrollTop = 0;
  }

  function closeReader() {
    state.messageId = null;
    renderList();
    renderReader();
  }

  function toggleStar(id) {
    var account = activeAccount();
    if (!account) return;
    var message = account.messages.filter(function (item) { return item.id === id; })[0];
    if (!message) return;
    message.starred = !message.starred;
    queueSave();
    renderList();
    renderReader();
  }

  function deleteMessage(id) {
    var account = activeAccount();
    if (!account) return;
    var message = account.messages.filter(function (item) { return item.id === id; })[0];
    if (!message) return;
    var wasTrash = message.folder === 'trash';
    if (wasTrash) {
      if (!window.confirm('Delete this message forever? This cannot be undone.')) return;
      account.messages = account.messages.filter(function (item) { return item.id !== id; });
    } else {
      message.folder = 'trash';
    }
    state.messageId = null;
    queueSave();
    render();
    showToast(wasTrash ? 'Deleted forever.' : 'Moved to Trash.');
  }

  function emptyTrash() {
    var account = activeAccount();
    if (!account) return;
    var count = account.messages.filter(function (message) { return message.folder === 'trash'; }).length;
    if (!count) return;
    if (!window.confirm('Empty the trash? ' + count + ' message' + (count === 1 ? '' : 's') + ' will be deleted forever.')) return;
    account.messages = account.messages.filter(function (message) { return message.folder !== 'trash'; });
    state.messageId = null;
    queueSave();
    render();
    showToast('Trash emptied.');
  }

  function switchAccount(id) {
    if (!state.vault || id === state.vault.activeId) return;
    if (!state.vault.accounts.some(function (account) { return account.id === id; })) return;
    state.vault.activeId = id;
    state.folder = 'inbox';
    state.messageId = null;
    state.search = '';
    state.shownImages.clear();
    var search = $('#search');
    if (search) search.value = '';
    queueSave();
    render();
    var account = activeAccount();
    if (account) showToast('Now reading ' + account.address + '.');
  }

  function switchFolder(folder) {
    if (folder !== 'inbox' && folder !== 'sent' && folder !== 'trash') return;
    state.folder = folder;
    state.messageId = null;
    state.search = '';
    var search = $('#search');
    if (search) search.value = '';
    render();
  }

  function replyTo(id) {
    var account = activeAccount();
    if (!account) return;
    var message = account.messages.filter(function (item) { return item.id === id; })[0];
    if (!message) return;
    var to = message.folder === 'sent' ? message.to : message.fromAddress;
    openCompose({
      to: to,
      subject: /^re:/i.test(message.subject) ? message.subject : 'Re: ' + message.subject
    });
  }

  /* --------------------------------------------------------------- modals */
  function openModal(id) {
    var modal = $('#' + id);
    if (!modal) return;
    modal.hidden = false;
    window.setTimeout(function () {
      var first = modal.querySelector('input, textarea, button');
      if (first) first.focus();
    }, 40);
  }

  function closeModal(id) {
    var modal = $('#' + id);
    if (modal) modal.hidden = true;
  }

  function closeAnyModal() {
    var open = $$('.modal').filter(function (modal) { return !modal.hidden; });
    if (open.length) {
      closeModal(open[open.length - 1].id);
      return true;
    }
    return false;
  }

  function openNewAddress() {
    if (!state.vault) return;
    if (state.vault.accounts.length >= MAX_ACCOUNTS) {
      showToast('You can keep 5 addresses open at once. Remove one before adding another.');
      return;
    }
    setError('#new-address-error', '');
    $('#new-local').value = '';
    updateAddressButtons();
    openModal('new-address-modal');
  }

  function handleNewAddress(event) {
    event.preventDefault();
    if (!state.vault) return;
    var local = cleanLocal($('#new-local').value);
    setError('#new-address-error', '');
    if (!local) {
      setError('#new-address-error', 'Choose a name for the new address.');
      $('#new-local').focus();
      return;
    }
    if (!validLocal(local)) {
      setError('#new-address-error', 'Use 2–24 letters, numbers, dots or dashes for the address name.');
      $('#new-local').focus();
      return;
    }
    if (state.vault.accounts.some(function (account) { return account.localPart === local; })) {
      setError('#new-address-error', 'That address is already open in this mailbox.');
      $('#new-local').focus();
      return;
    }
    if (state.vault.accounts.length >= MAX_ACCOUNTS) {
      setError('#new-address-error', 'You can keep 5 addresses open at once.');
      return;
    }
    var account = makeAccount(local);
    state.vault.accounts.push(account);
    state.vault.activeId = account.id;
    state.folder = 'inbox';
    state.messageId = null;
    state.search = '';
    state.shownImages.clear();
    queueSave();
    closeModal('new-address-modal');
    render();
    var search = $('#search');
    if (search) search.value = '';
    showToast(account.address + ' is ready.');
  }

  function openCompose(prefill) {
    var account = activeAccount();
    if (!account) return;
    var data = prefill || {};
    $('#compose-from').textContent = account.address;
    $('#compose-to').value = data.to || '';
    $('#compose-subject').value = data.subject || '';
    $('#compose-body').value = data.body || '';
    setError('#compose-error', '');
    openModal('compose-modal');
    window.setTimeout(function () {
      var to = $('#compose-to');
      if (to) to.focus();
    }, 60);
  }

  function handleCompose(event) {
    event.preventDefault();
    var account = activeAccount();
    if (!account) return;
    var to = $('#compose-to').value.trim();
    var subject = $('#compose-subject').value.trim();
    var body = $('#compose-body').value.trim();
    setError('#compose-error', '');
    if (!validEmail(to)) {
      setError('#compose-error', 'Enter a complete email address, like friend@example.com.');
      $('#compose-to').focus();
      return;
    }
    if (!body) {
      setError('#compose-error', 'Write a message first.');
      $('#compose-body').focus();
      return;
    }
    var message = makeMessage({
      folder: 'sent',
      fromName: 'Me',
      fromAddress: account.address,
      to: to,
      subject: subject || '(no subject)',
      text: body,
      read: true,
      date: new Date().toISOString()
    });
    account.messages.push(message);
    state.folder = 'sent';
    state.messageId = message.id;
    state.search = '';
    var search = $('#search');
    if (search) search.value = '';
    queueSave();
    closeModal('compose-modal');
    render();
    showToast('Saved to Sent. This demo does not deliver mail.');
  }

  function copyAddress() {
    var account = activeAccount();
    if (!account) return;
    var address = account.address;
    function done() { showToast('Address copied.'); }
    function fallback() {
      try {
        var field = document.createElement('textarea');
        field.value = address;
        field.style.position = 'fixed';
        field.style.opacity = '0';
        document.body.appendChild(field);
        field.select();
        document.execCommand('copy');
        field.remove();
        done();
      } catch (error) {
        showToast('Copy the address from the top of the inbox.');
      }
    }
    if (navigator.clipboard && typeof navigator.clipboard.writeText === 'function') {
      navigator.clipboard.writeText(address).then(done).catch(fallback);
    } else {
      fallback();
    }
  }

  async function lockMailbox() {
    var button = $('#lock-btn');
    if (button) button.disabled = true;
    await flushSave();
    state.vault = null;
    state.key = null;
    state.salt = null;
    state.messageId = null;
    state.shownImages.clear();
    if (button) button.disabled = false;
    showUnlock('Mailbox locked. Enter your passcode to open it again.');
  }

  /* --------------------------------------------------------------- events */
  function bind() {
    $('#create-form').addEventListener('submit', handleCreate);
    $('#unlock-form').addEventListener('submit', handleUnlock);
    $('#new-address-form').addEventListener('submit', handleNewAddress);
    $('#compose-form').addEventListener('submit', handleCompose);

    $$('.folder-btn').forEach(function (button) {
      button.addEventListener('click', function () { switchFolder(button.getAttribute('data-folder')); });
    });
    $('#account-list').addEventListener('click', function (event) {
      var button = event.target.closest('[data-account]');
      if (button) switchAccount(button.getAttribute('data-account'));
    });
    $('#message-list').addEventListener('click', function (event) {
      var button = event.target.closest('[data-message]');
      if (button) openMessage(button.getAttribute('data-message'));
    });
    $('#reader-article').addEventListener('click', function (event) {
      var show = event.target.closest('[data-show-images]');
      if (show) {
        state.shownImages.add(show.getAttribute('data-show-images'));
        renderReader();
        return;
      }
      var star = event.target.closest('[data-star]');
      if (star) { toggleStar(star.getAttribute('data-star')); return; }
      var del = event.target.closest('[data-delete]');
      if (del) { deleteMessage(del.getAttribute('data-delete')); return; }
      var reply = event.target.closest('[data-reply]');
      if (reply) { replyTo(reply.getAttribute('data-reply')); return; }
      if (event.target.closest('[data-close-reader]')) closeReader();
    });
    $('#search').addEventListener('input', function (event) {
      state.search = event.target.value;
      renderList();
    });
    $('#copy-address').addEventListener('click', copyAddress);
    ['#compose-btn', '#compose-top'].forEach(function (selector) {
      var button = $(selector);
      if (button) button.addEventListener('click', function () { openCompose(); });
    });
    ['#new-address-top', '#new-address-hint', '#side-new-address'].forEach(function (selector) {
      var button = $(selector);
      if (button) button.addEventListener('click', openNewAddress);
    });
    $('#empty-trash').addEventListener('click', emptyTrash);
    $('#privacy-btn').addEventListener('click', function () { openModal('privacy-modal'); });
    $('#lock-btn').addEventListener('click', lockMailbox);

    document.addEventListener('click', function (event) {
      var closer = event.target.closest('[data-close]');
      if (closer) closeModal(closer.getAttribute('data-close'));
    });
    document.addEventListener('keydown', function (event) {
      if (event.key === 'Escape') {
        if (closeAnyModal()) return;
        if ($('#app-view').classList.contains('reader-open')) closeReader();
      }
    });
    // Clear the inline error as soon as the person starts correcting it.
    ['#create-form', '#unlock-form', '#new-address-form', '#compose-form'].forEach(function (selector) {
      var form = $(selector);
      if (!form) return;
      form.addEventListener('input', function () {
        var error = form.querySelector('.form-error');
        if (error) error.textContent = '';
      });
    });
  }

  function init() {
    bind();
    var record = readRecord();
    if (record) {
      showUnlock();
    } else {
      showCreate();
    }
    if (!cryptoReady) {
      setError('#create-error', 'This browser cannot create the encrypted mailbox. Please use a current browser.');
      var createButton = $('#create-form button[type="submit"]');
      if (createButton) createButton.disabled = true;
      var unlockButton = $('#unlock-form button[type="submit"]');
      if (unlockButton) unlockButton.disabled = true;
    }
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
  else init();
})();
