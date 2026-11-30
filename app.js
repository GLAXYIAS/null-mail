/* Null Mail — a free private inbox that lives in this browser.
   New addresses receive mail through the free DuckMail API; addresses made
   earlier stay on Mail.tm. The mailbox login and the downloaded messages are
   saved with AES-GCM, keyed from the user's passcode. There is no server of
   our own and no ad code. */
(function () {
  'use strict';

  var VAULT_KEY = 'nullmail.vault.v1';
  var MAIL_API = 'https://sczkzwfcpmngwglbydmu.supabase.co/functions/v1/null-mail-relay';
  var MAIL_PROVIDERS = { duck: '/duck', tm: '' };
  function providerBase(provider) { return MAIL_API + (MAIL_PROVIDERS[provider] === '/duck' ? '/duck' : ''); }
  function accountProvider(account) { return account && account.api && account.api.provider === 'duck' ? 'duck' : 'tm'; }
  function pickDomain(list) {
    if (!list || !list.length) return null;
    for (var i = 0; i < list.length; i++) {
      if (list[i].domain === 'duckmail.sbs') return list[i];
    }
    return list[0];
  }
  var MAX_ACCOUNTS = 5;
  var KEY_ITERATIONS = 180000;
  var POLL_MS = 60000;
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
    busy: false,
    domains: null,
    domain: '',
    polling: false,
    lastPollAt: 0,
    pollTimer: 0,
    statusTimer: 0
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

  function delay(ms) {
    return new Promise(function (resolve) { window.setTimeout(resolve, ms); });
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
    if (span) {
      if (busy) {
        if (!span.getAttribute('data-normal')) span.setAttribute('data-normal', span.textContent);
        span.textContent = busyText || 'Working…';
      } else {
        span.textContent = normalText || span.getAttribute('data-normal') || span.textContent;
      }
    }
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
    if (/^https:\/\/[^\s"'<>]+$/i.test(src)) return src;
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

  /* The locked mailbox lives in the browser's larger store (IndexedDB) instead
     of the small one (about 5 MB). A mailbox saved by an older version is moved
     over on the first visit, so no mail is lost. */
  var DB_NAME = 'nullmail';
  var DB_STORE = 'vault';
  var DB_KEY = 'mailbox';
  var dbPromise = null;

  function openDb() {
    return new Promise(function (resolve, reject) {
      if (!window.indexedDB) { reject(new Error('no-idb')); return; }
      var request = window.indexedDB.open(DB_NAME, 1);
      request.onupgradeneeded = function () {
        var database = request.result;
        if (!database.objectStoreNames.contains(DB_STORE)) database.createObjectStore(DB_STORE);
      };
      request.onsuccess = function () { resolve(request.result); };
      request.onerror = function () { reject(request.error || new Error('idb')); };
    });
  }

  function db() {
    if (!dbPromise) {
      dbPromise = openDb().catch(function (error) {
        dbPromise = null;
        throw error;
      });
    }
    return dbPromise;
  }

  function readDb() {
    return db().then(function (database) {
      return new Promise(function (resolve, reject) {
        var tx = database.transaction(DB_STORE, 'readonly');
        var request = tx.objectStore(DB_STORE).get(DB_KEY);
        request.onsuccess = function () { resolve(request.result || null); };
        request.onerror = function () { reject(request.error || new Error('idb-read')); };
      });
    });
  }

  function writeDb(record) {
    return db().then(function (database) {
      return new Promise(function (resolve, reject) {
        var tx = database.transaction(DB_STORE, 'readwrite');
        tx.objectStore(DB_STORE).put(record, DB_KEY);
        tx.oncomplete = function () { resolve(true); };
        tx.onerror = function () { reject(tx.error || new Error('idb-write')); };
        tx.onabort = function () { reject(tx.error || new Error('idb-abort')); };
      });
    });
  }

  function readLegacyRecord() {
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

  async function readRecord() {
    var record = null;
    try {
      record = await readDb();
    } catch (error) {
      record = null;
    }
    if (!record) {
      var legacy = readLegacyRecord();
      if (legacy) {
        try {
          await writeDb(legacy);
          try { window.localStorage.removeItem(VAULT_KEY); } catch (error) { /* keep a copy */ }
          record = legacy;
        } catch (error) {
          return legacy;
        }
      }
    }
    return record;
  }

  async function persistVault(vault, key, salt, iterations) {
    var record = await encryptVault(vault, key, salt, iterations);
    try {
      await writeDb(record);
      try { window.localStorage.removeItem(VAULT_KEY); } catch (error) { /* nothing */ }
    } catch (error) {
      // Very old browser: save in the small store rather than lose the mail.
      window.localStorage.setItem(VAULT_KEY, JSON.stringify(record));
    }
    checkStorageSpace();
    return record;
  }

  function showStorageNote(text) {
    var el = $('#storage-note');
    if (!el) return;
    if (text) {
      el.textContent = text;
      el.hidden = false;
    } else {
      el.hidden = true;
      el.textContent = '';
    }
  }

  function checkStorageSpace() {
    if (!navigator.storage || typeof navigator.storage.estimate !== 'function') return;
    navigator.storage.estimate().then(function (info) {
      if (!info || !info.quota || !info.usage) return;
      var share = info.usage / info.quota;
      if (share >= 0.85) {
        showStorageNote('This browser is almost full, so new mail may stop saving. Delete messages you do not need.');
      } else if (share >= 0.7) {
        showStorageNote('This browser is filling up. Delete messages you do not need so new mail keeps saving.');
      } else {
        showStorageNote('');
      }
    }).catch(function () { /* the browser cannot tell us; stay quiet */ });
  }

  function keepStorage() {
    if (navigator.storage && typeof navigator.storage.persist === 'function') {
      navigator.storage.persist().catch(function () { /* not a problem */ });
    }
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

  /* --------------------------------------------------------------- real mail */
  function setDomain(domain) {
    state.domain = domain || '';
    ['#create-domain', '#new-domain'].forEach(function (selector) {
      var el = $(selector);
      if (el) el.textContent = domain ? '@' + domain : '@free mail';
    });
    var note = $('#domain-note');
    if (note) {
      note.textContent = domain
        ? 'Your address will end in @' + domain + ', the free mail partner\'s domain. It is not @null.com, and sending is not part of the free plan.'
        : 'Free inboxes use the mail partner\'s domain, not null.com. Sending is not part of the free plan.';
    }
    $$('[data-demo-address]').forEach(function (el) {
      el.textContent = el.getAttribute('data-demo-address') + '@' + (domain || 'null.mail');
    });
  }

  async function ensureDomains() {
    if (state.domains && state.domains.length) return state.domains;
    var res = await fetch(providerBase('duck') + '/domains', { headers: { Accept: 'application/json' } });
    if (!res.ok) throw new Error('domains');
    var data = await res.json();
    var raw = Array.isArray(data) ? data : (data['hydra:member'] || []);
    var list = raw.filter(function (item) {
      return item && item.domain && item.isActive !== false && !item.isPrivate;
    }).map(function (item) { return { id: item.id, domain: item.domain }; });
    if (!list.length) throw new Error('domains');
    state.domains = list;
    setDomain(pickDomain(list).domain);
    return list;
  }

  function makePassword() {
    var alphabet = 'ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz23456789';
    var bytes = randomBytes(24);
    var out = '';
    for (var i = 0; i < bytes.length; i++) out += alphabet.charAt(bytes[i] % alphabet.length);
    return out;
  }

  async function loginRaw(address, password, provider) {
    var res = await fetch(providerBase(provider) + '/token', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json', Accept: 'application/json' },
      body: JSON.stringify({ address: address, password: password })
    });
    if (!res.ok) throw new Error('login');
    var data = await res.json();
    if (!data || !data.token) throw new Error('login');
    return data.token;
  }

  async function createRealAccount(local) {
    var provider = 'duck';
    var domains = await ensureDomains();
    var domain = pickDomain(domains).domain;
    var address = local + '@' + domain;
    var password = makePassword();
    var res = await fetch(providerBase(provider) + '/accounts', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json', Accept: 'application/json' },
      body: JSON.stringify({ address: address, password: password, expiresIn: -1 })
    });
    if (res.status === 422) {
      var taken = new Error('taken');
      taken.code = 'taken';
      throw taken;
    }
    if (res.status === 429) {
      var slow = new Error('slow');
      slow.code = 'slow';
      throw slow;
    }
    if (!res.ok) throw new Error('create');
    var token = await loginRaw(address, password, provider);
    return {
      id: uid(),
      localPart: local,
      address: address,
      createdAt: new Date().toISOString(),
      api: { password: password, token: token, tokenAt: Date.now(), domain: domain, provider: provider },
      messages: []
    };
  }

  async function mailRequest(account, path, options) {
    var opts = options || {};
    var headers = { Accept: 'application/json' };
    if (opts.headers) {
      Object.keys(opts.headers).forEach(function (key) { headers[key] = opts.headers[key]; });
    }
    var provider = accountProvider(account);
    if (account.api && account.api.token) headers.Authorization = 'Bearer ' + account.api.token;
    var res = await fetch(providerBase(provider) + path, {
      method: opts.method || 'GET',
      headers: headers,
      body: opts.body
    });
    if (res.status === 401 && !opts.retried && account.api && account.api.password) {
      var token = await loginRaw(account.address, account.api.password, provider);
      account.api.token = token;
      account.api.tokenAt = Date.now();
      queueSave();
      return mailRequest(account, path, Object.assign({}, opts, { retried: true }));
    }
    return res;
  }

  function parseHtml(html) {
    var out = { text: '', images: [] };
    if (!html) return out;
    try {
      var doc = new DOMParser().parseFromString(String(html), 'text/html');
      $$('script, style, noscript, head', doc).forEach(function (node) { node.remove(); });
      out.text = (doc.body ? doc.body.textContent : '')
        .replace(/\r/g, '')
        .replace(/[ \t]+\n/g, '\n')
        .replace(/\n{3,}/g, '\n\n')
        .trim();
      var seen = {};
      $$('img[src]', doc).forEach(function (img) {
        var src = img.getAttribute('src') || '';
        if (!/^https?:\/\/[^\s"'<>]+$/i.test(src)) return;
        if (seen[src]) return;
        seen[src] = true;
        out.images.push(src);
      });
    } catch (error) { /* keep whatever we have */ }
    return out;
  }

  async function loadDetail(account, message) {
    var res = await mailRequest(account, '/messages/' + encodeURIComponent(message.id));
    if (res.status === 404 || res.status === 400) {
      message.needDetail = false;
      message.detailError = '';
      return true;
    }
    if (!res.ok) {
      // The free mail host is busy. Keep the first part and let them try again.
      message.detailError = res.status === 429 ? 'busy' : 'error';
      return false;
    }
    var data = await res.json();
    var html = Array.isArray(data.html) ? data.html.join('\n') : (data.html || '');
    var parsed = parseHtml(html);
    message.text = String(data.text || parsed.text || data.intro || message.text || '').trim();
    message.images = parsed.images;
    message.attachments = (data.attachments || []).length;
    message.needDetail = false;
    message.detailError = '';
    return true;
  }

  async function ensureDetail(account, message) {
    if (!message || !message.needDetail || message.loadingDetail) return;
    message.loadingDetail = true;
    message.detailError = '';
    renderReader();
    var ok = false;
    try {
      ok = await loadDetail(account, message);
    } catch (error) {
      message.detailError = 'error';
    }
    message.loadingDetail = false;
    if (ok) queueSave();
    renderReader();
  }

  // Save the whole message, not just the first lines, so the locked copy in
  // this browser stays complete after the free mail host's short window.
  async function saveBodies(account) {
    var pending = account.messages.filter(function (message) {
      return message.real && message.needDetail && !message.loadingDetail && !message.autoFailed && message.folder === 'inbox';
    });
    if (!pending.length) return;
    var saved = 0;
    for (var i = 0; i < pending.length && saved < 3; i++) {
      var message = pending[i];
      message.loadingDetail = true;
      var ok = false;
      try {
        ok = await loadDetail(account, message);
      } catch (error) {
        message.detailError = 'error';
      }
      message.loadingDetail = false;
      if (ok) {
        saved++;
        queueSave();
      } else if (message.detailError === 'busy') {
        break;
      } else {
        message.autoFailed = true;
      }
    }
    if (saved) render();
  }

  function findMessage(account, id) {
    for (var i = 0; i < account.messages.length; i++) {
      if (account.messages[i].id === id) return account.messages[i];
    }
    return null;
  }

  async function refreshAccount(account) {
    if (!account.api) return false;
    var res = await mailRequest(account, '/messages?page=1');
    if (res.status === 429) {
      var slow = new Error('slow');
      slow.code = 'slow';
      throw slow;
    }
    if (!res.ok) throw new Error('list');
    var data = await res.json();
    var items = Array.isArray(data) ? data : (data['hydra:member'] || []);
    var changed = false;
    items.forEach(function (item) {
      var existing = findMessage(account, item.id);
      var from = item.from || {};
      if (existing) {
        if (!existing.read && item.seen) {
          existing.read = true;
          changed = true;
        }
        return;
      }
      account.messages.push({
        id: item.id,
        folder: 'inbox',
        fromName: from.name || from.address || 'Unknown sender',
        fromAddress: from.address || '',
        to: (item.to && item.to[0] && item.to[0].address) || account.address,
        subject: item.subject || '(no subject)',
        text: item.intro || '',
        images: [],
        attachments: item.hasAttachments ? 1 : 0,
        read: !!item.seen,
        starred: false,
        date: item.createdAt || new Date().toISOString(),
        needDetail: true,
        real: true
      });
      changed = true;
    });

    if (changed) {
      queueSave();
      render();
    }
    return true;
  }

  function setStatus(text, live) {
    var el = $('#sync-status');
    if (!el) return;
    window.clearTimeout(state.statusTimer);
    el.textContent = text || '';
    el.classList.toggle('live', !!live);
    if (text) {
      state.statusTimer = window.setTimeout(function () {
        el.textContent = '';
        el.classList.remove('live');
      }, 4500);
    }
  }

  function setRefreshing(on) {
    $$('#refresh-btn, #refresh-top').forEach(function (button) { button.disabled = !!on; });
  }

  async function pollAll(manual) {
    if (!state.vault || state.polling) return;
    if (!manual && Date.now() - state.lastPollAt < 20000) return;
    state.lastPollAt = Date.now();
    var account = activeAccount();
    if (!account || !account.api) {
      if (manual) setStatus('This address is an old demo and cannot receive mail. Create a new address to go live.');
      return;
    }
    state.polling = true;
    setRefreshing(true);
    if (manual) setStatus('Checking for new mail…');
    var label = 'Up to date.';
    var live = true;
    try {
      await refreshAccount(account);
      await saveBodies(account);
    } catch (error) {
      live = false;
      label = error && error.code === 'slow'
        ? 'The free mail host is busy. We will try again in a minute.'
        : 'The free mail host did not answer. We will try again.';
    }
    state.polling = false;
    setRefreshing(false);
    setStatus(label, live);
  }

  function startPolling() {
    window.clearInterval(state.pollTimer);
    state.pollTimer = window.setInterval(function () {
      if (!document.hidden) pollAll(false);
    }, POLL_MS);
  }

  /* --------------------------------------------------------------- mailbox data */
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
        if (!message.images) message.images = [];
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
    return findMessage(account, state.messageId);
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
      'YOUR FREE INBOX',
      'Create your private inbox',
      'Choose an address and a passcode. Real mail arrives here, and this browser keeps it locked.'
    );
    setError('#create-error', '');
    setError('#unlock-error', '');
    document.title = 'Null Mail — private email, free forever';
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
      message || 'Your inbox is encrypted in this browser. Enter your passcode to open it.'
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
    keepStorage();
    checkStorageSpace();
    startPolling();
    pollAll(true);
  }

  /* --------------------------------------------------------------- auth actions */
  function createErrorMessage(error) {
    if (error && error.code === 'taken') return 'That address is already taken on the free mail host. Try another name.';
    if (error && error.code === 'slow') return 'The free mail host is busy. Wait a minute and try again.';
    if (error && error.message === 'login') return 'The inbox was made but could not be opened. Refresh the page and try again.';
    return 'The free mail host did not answer. Check your connection and try again.';
  }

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
      var account = await createRealAccount(local);
      var vault = { version: 1, accounts: [account], activeId: account.id, createdAt: new Date().toISOString() };
      await persistVault(vault, key, salt);
      state.busy = false;
      $('#create-form').reset();
      $('#create-local').value = 'you';
      openMailbox(vault, key, salt, KEY_ITERATIONS);
    } catch (error) {
      state.busy = false;
      setError('#create-error', createErrorMessage(error));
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
    var record = await readRecord();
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
    var tag = $('.local-demo-tag');
    if (tag) tag.textContent = account.api ? 'FREE INBOX' : 'OLD DEMO';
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
      inbox: ['FREE INBOX', 'Inbox', 'Real messages for this address.'],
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
      addressHint.innerHTML = account.api
        ? 'Your address: <strong>' + escapeHtml(account.address) + '</strong>'
        : '<strong>' + escapeHtml(account.address) + '</strong> is an old demo address and cannot receive mail. Create a new address to go live.';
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
        inbox: ['No mail yet', state.search ? 'No messages match that search.' : 'Share your address and real mail will arrive here.'],
        trash: ['Trash is empty', state.search ? 'No messages match that search.' : 'Messages you delete will wait here until you empty the trash.']
      };
      var empty = emptyCopy[state.folder] || emptyCopy.inbox;
      var icon = state.folder === 'trash' ? '#i-trash' : '#i-inbox';
      list.innerHTML = '<div class="empty-list"><div class="empty-icon"><svg class="icon"><use href="' + icon + '"/></svg></div>' +
        '<h2>' + escapeHtml(empty[0]) + '</h2><p>' + escapeHtml(empty[1]) + '</p></div>';
      return;
    }

    list.innerHTML = messages.map(function (message) {
      var who = message.fromName;
      var avatarName = message.fromName;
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

    var isTrash = message.folder === 'trash';
    var kicker = isTrash ? 'IN TRASH' : 'MESSAGE';
    var paragraphs = String(message.text || '').split(/\n{2,}/).filter(function (part) { return part.trim(); });
    if (!paragraphs.length) paragraphs = ['(No message text.)'];

    var pics = (message.images && message.images.length)
      ? message.images
      : (message.image && message.image.src ? [message.image.src] : []);
    pics = pics.map(safeImageSrc).filter(Boolean).slice(0, 8);
    var imageHtml = '';
    if (pics.length && state.shownImages.has(message.id)) {
      imageHtml = pics.map(function (src) {
        return '<figure class="mail-image"><img src="' + escapeHtml(src) + '" alt="Picture from this email" loading="lazy" referrerpolicy="no-referrer"><figcaption>Picture shown because you asked.</figcaption></figure>';
      }).join('');
    } else if (pics.length) {
      imageHtml = '<div class="image-shield"><div class="image-shield-icon"><svg class="icon"><use href="#i-image-off"/></svg></div>' +
        '<div class="image-shield-copy"><strong>Images hidden</strong>' +
        '<p>This message contains ' + pics.length + ' picture' + (pics.length === 1 ? '' : 's') + '. Loading ' + (pics.length === 1 ? 'it' : 'them') + ' could tell the sender when and where you opened this email.</p>' +
        '<button type="button" class="show-images-btn" data-show-images="' + escapeHtml(message.id) + '"><svg class="icon"><use href="#i-eye-off"/></svg> Show images</button>' +
        '</div></div>';
    }

    var attachmentNote = '';
    if (message.attachments) {
      attachmentNote = '<p class="reader-attachment-note">This message has an attachment. The free inbox does not download files yet.</p>';
    }

    var detailNote = '';
    if (message.needDetail) {
      var detailCopy = message.loadingDetail
        ? 'Loading the rest of this message…'
        : (message.detailError === 'busy' ? 'The free mail host is busy. Wait a minute, then try again.' : 'Showing the first part of this message.');
      detailNote = '<div class="reader-loading"><span>' + escapeHtml(detailCopy) + '</span>' +
        (message.loadingDetail ? '' : '<button type="button" class="text-btn" data-load-detail="' + escapeHtml(message.id) + '">Load the whole message</button>') +
        '</div>';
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
        '<div class="reader-avatar">' + escapeHtml(initials(message.fromName)) + '</div>' +
        '<div class="reader-meta-text"><strong>' + escapeHtml(message.fromName) + '</strong><span>' + escapeHtml(message.fromAddress) + ' · to ' + escapeHtml(message.to) + '</span></div>' +
        '<div class="reader-date"><span>' + escapeHtml(fullDate(message.date)) + '</span><span>Received</span></div>' +
      '</div>' +
      '<div class="reader-body">' + paragraphs.map(function (part) {
        return '<p>' + escapeHtml(part).replace(/\n/g, '<br>') + '</p>';
      }).join('') + '</div>' +
      detailNote +
      attachmentNote +
      imageHtml +
      '<div class="reader-foot">' +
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
  function markSeen(account, message) {
    if (!message.real || !account.api) return;
    mailRequest(account, '/messages/' + encodeURIComponent(message.id), {
      method: 'PATCH',
      headers: { 'Content-Type': 'application/merge-patch+json' },
      body: JSON.stringify({ seen: true })
    }).catch(function () { /* local state still shows it read */ });
  }

  function openMessage(id) {
    var account = activeAccount();
    if (!account) return;
    var message = findMessage(account, id);
    if (!message) return;
    if (message.folder === 'inbox' && !message.read) {
      message.read = true;
      markSeen(account, message);
      queueSave();
    }
    state.messageId = id;
    renderList();
    renderReader();
    var reader = $('#reader');
    if (reader) reader.scrollTop = 0;
    ensureDetail(account, message);
  }

  function closeReader() {
    state.messageId = null;
    renderList();
    renderReader();
  }

  function toggleStar(id) {
    var account = activeAccount();
    if (!account) return;
    var message = findMessage(account, id);
    if (!message) return;
    message.starred = !message.starred;
    queueSave();
    renderList();
    renderReader();
  }

  function deleteOnServer(account, message) {
    if (!message.real || !account.api) return;
    mailRequest(account, '/messages/' + encodeURIComponent(message.id), { method: 'DELETE' })
      .catch(function () { /* the copy on this device is already gone */ });
  }

  function deleteMessage(id) {
    var account = activeAccount();
    if (!account) return;
    var message = findMessage(account, id);
    if (!message) return;
    var wasTrash = message.folder === 'trash';
    if (wasTrash) {
      if (!window.confirm('Delete this message forever? This cannot be undone.')) return;
      account.messages = account.messages.filter(function (item) { return item.id !== id; });
      deleteOnServer(account, message);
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
    var trashed = account.messages.filter(function (message) { return message.folder === 'trash'; });
    if (!trashed.length) return;
    if (!window.confirm('Empty the trash? ' + trashed.length + ' message' + (trashed.length === 1 ? '' : 's') + ' will be deleted forever.')) return;
    trashed.forEach(function (message) { deleteOnServer(account, message); });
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
    pollAll(false);
  }

  function switchFolder(folder) {
    if (folder !== 'inbox' && folder !== 'trash') return;
    state.folder = folder;
    state.messageId = null;
    state.search = '';
    var search = $('#search');
    if (search) search.value = '';
    render();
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
    ensureDomains().catch(function () { /* checked when they press create */ });
  }

  async function handleNewAddress(event) {
    event.preventDefault();
    if (!state.vault || state.busy) return;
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
    var button = $('#new-address-form button[type="submit"]');
    state.busy = true;
    setBusy(button, true, 'Creating address…');
    try {
      var account = await createRealAccount(local);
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
      pollAll(false);
    } catch (error) {
      setError('#new-address-error', createErrorMessage(error));
    } finally {
      state.busy = false;
      setBusy(button, false, 'Creating address…', 'Create address');
    }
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
    window.clearInterval(state.pollTimer);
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
      var load = event.target.closest('[data-load-detail]');
      if (load) {
        var account = activeAccount();
        var message = account ? findMessage(account, load.getAttribute('data-load-detail')) : null;
        if (account && message) ensureDetail(account, message);
        return;
      }
      if (event.target.closest('[data-close-reader]')) closeReader();
    });
    $('#search').addEventListener('input', function (event) {
      state.search = event.target.value;
      renderList();
    });
    $('#copy-address').addEventListener('click', copyAddress);
    ['#refresh-btn', '#refresh-top'].forEach(function (selector) {
      var button = $(selector);
      if (button) button.addEventListener('click', function () { pollAll(true); });
    });
    ['#new-address-top', '#new-address-hint', '#side-new-address'].forEach(function (selector) {
      var button = $(selector);
      if (button) button.addEventListener('click', openNewAddress);
    });
    $('#empty-trash').addEventListener('click', emptyTrash);
    $('#privacy-btn').addEventListener('click', function () { openModal('privacy-modal'); });
    $('#lock-btn').addEventListener('click', lockMailbox);

    window.addEventListener('focus', function () { if (state.vault) pollAll(false); });
    document.addEventListener('visibilitychange', function () {
      if (!document.hidden && state.vault) pollAll(false);
    });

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
    ['#create-form', '#unlock-form', '#new-address-form'].forEach(function (selector) {
      var form = $(selector);
      if (!form) return;
      form.addEventListener('input', function () {
        var error = form.querySelector('.form-error');
        if (error) error.textContent = '';
      });
    });
  }

  async function init() {
    bind();
    var record = null;
    try {
      record = await readRecord();
    } catch (error) {
      record = readLegacyRecord();
    }
    if (record) {
      showUnlock();
    } else {
      showCreate();
    }
    ensureDomains().catch(function () {
      setDomain('');
    });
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
