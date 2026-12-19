// Bilibili At Guard — content script (isolated world).
// Scans the comment area through open shadow roots, hides comments that
// @-mention someone (or match user rules), keeps the capture chip in sync and
// mirrors records into chrome.storage for the side panel.
(() => {
  'use strict';

  const HOST_SEL = 'bili-comments';
  const THREAD_SEL = 'bili-comment-thread-renderer';
  const CLASSIC_SEL = '.reply-item';
  const SPACE_RE = /space\.bilibili\.com\/(\d+)/;
  const BV_RE = /\/video\/(BV[0-9A-Za-z]+)/;
  const AT_TEXT_RE = /[@＠]\u200b?[\w\u4e00-\u9fa5]/;
  // Exact whitelist of comment-unit tags; everything else (hosts, replies
  // containers, menus, popovers, aux renderers) must never be treated as a
  // comment unit, so user rules can't match their empty text.
  const UNIT_TAGS = ['BILI-COMMENT-RENDERER', 'BILI-COMMENT-REPLY-RENDERER', 'BILI-COMMENT-THREAD-RENDERER'];
  const SCAN_INTERVAL_MS = 2000;
  const SAVE_DEBOUNCE_MS = 400;
  const PROBE_TIMEOUT_MS = 500;
  const API_TIMEOUT_MS = 20000;
  const MAX_RECORDS = 3000;

  const DEFAULT_SETTINGS = { enabled: true, exemptSelf: true };
  const DEFAULT_STATS = { captured: 0, deleted: 0, blocked: 0, reported: 0 };

  const state = {
    settings: { ...DEFAULT_SETTINGS },
    rules: [],
    whitelist: [],
    records: {},
    stats: { ...DEFAULT_STATS },
    recordsEpoch: 0,
    itemsByUid: new Map(),
    units: new Map(),
    sessionRestored: new Set(),
    hiddenIds: new Set(),
    page: null,
    probeAlive: false,
    missingRpid: 0,
    missingMid: 0,
    unitCount: 0,
    url: location.href,
    chip: null,
    saveTimer: 0,
    scanBusy: false,
  };

  // ---------- shared DOM walking (open shadow roots included) ----------

  function deepCollect(root, selector, out, depth) {
    if (!root || depth > 10) return out;
    try {
      root.querySelectorAll(selector).forEach((el) => out.add(el));
    } catch {
      return out;
    }
    // A host passed in as root never matches inside its own shadow tree, so
    // enter the shadow root itself first (a ShadowRoot has no .shadowRoot, so
    // this cannot loop) before walking the light children below.
    if (root.shadowRoot) deepCollect(root.shadowRoot, selector, out, depth + 1);
    let children;
    try {
      children = root.querySelectorAll('*');
    } catch {
      return out;
    }
    for (const el of children) {
      if (el.shadowRoot) deepCollect(el.shadowRoot, selector, out, depth + 1);
    }
    return out;
  }

  // ---------- probe bridge ----------

  function probeRequest(type, resultType, timeoutMs) {
    return new Promise((resolve) => {
      let done = false;
      const onMsg = (e) => {
        if (e.source !== window || e.origin !== location.origin) return;
        const msg = e.data;
        if (!msg || msg.type !== resultType || msg.from !== 'bag-probe') return;
        done = true;
        window.removeEventListener('message', onMsg);
        resolve(msg);
      };
      window.addEventListener('message', onMsg);
      window.postMessage({ type }, location.origin);
      setTimeout(() => {
        if (!done) {
          window.removeEventListener('message', onMsg);
          resolve(null);
        }
      }, timeoutMs);
    });
  }

  // ---------- page info ----------

  function urlBvid() {
    return (location.pathname.match(BV_RE) || [])[1] || '';
  }

  function mergePage(page) {
    if (!page) return;
    const prev = state.page || {};
    state.page = {
      bvid: page.bvid || prev.bvid || urlBvid(),
      aid: page.aid || prev.aid || '',
      ownerMid: page.ownerMid || prev.ownerMid || '',
      title: page.title || prev.title || document.title,
      myMid: page.myMid || prev.myMid || '',
    };
  }

  async function fetchVideoInfo(bvid) {
    try {
      const res = await chrome.runtime.sendMessage({ type: 'BAG_VIEW', bvid });
      if (res && res.aid) {
        mergePage({ bvid, aid: res.aid, ownerMid: res.ownerMid, title: res.title });
        return res;
      }
    } catch {
      // service worker unavailable
    }
    return null;
  }

  async function ensurePageInfo() {
    const info = await probeRequest('BAG_PAGE_INFO', 'BAG_PAGE_INFO_RESULT', PROBE_TIMEOUT_MS);
    if (info) {
      state.probeAlive = true;
      mergePage(info.page);
    }
    if (!state.page) {
      state.page = { bvid: urlBvid(), aid: '', ownerMid: '', title: document.title, myMid: '' };
    }
    if (!state.page.aid && state.page.bvid) await fetchVideoInfo(state.page.bvid);
  }

  // ---------- records ----------

  function recordIdFor(item) {
    const bvid = (state.page && state.page.bvid) || urlBvid() || 'unknown';
    return item.rpid ? `${bvid}_${item.rpid}` : `${bvid}_u${item.uid}`;
  }

  function makeRecord(item, id) {
    return {
      id,
      rpid: item.rpid || null,
      oid: (state.page && state.page.aid) || null,
      bvid: (state.page && state.page.bvid) || urlBvid() || 'unknown',
      videoTitle: (state.page && state.page.title) || document.title,
      mid: item.mid || null,
      uname: item.uname || '未知用户',
      text: (item.message || '').slice(0, 240),
      mentions: (item.mentions || []).map((m) => m.name).filter(Boolean).slice(0, 5),
      status: 'hidden',
      // Tagged with the records epoch so a stale copy can't be resurrected
      // after a cleanup bumped it (see scheduleSave's merge).
      epoch: state.recordsEpoch,
      ts: Date.now(),
    };
  }

  function pruneRecords(records) {
    const entries = Object.values(records);
    if (entries.length <= MAX_RECORDS) return;
    let toDrop = entries.length - MAX_RECORDS;
    // Oldest first. Finished records give way before hidden ones, but hidden
    // records (the panel's normal pending state) are dropped too — the cap
    // must always bite, matching the startup cleanup's session-scoped design.
    for (const r of entries.filter((r) => r.status !== 'hidden').sort((a, b) => a.ts - b.ts)) {
      if (toDrop-- <= 0) break;
      delete records[r.id];
    }
    if (toDrop > 0) {
      for (const r of entries.filter((r) => r.status === 'hidden').sort((a, b) => a.ts - b.ts)) {
        if (toDrop-- <= 0) break;
        delete records[r.id];
      }
    }
  }

  function scheduleSave() {
    clearTimeout(state.saveTimer);
    state.saveTimer = setTimeout(async () => {
      // Read-merge-write: the panel and the service worker write the same
      // keys (status changes, counter bumps, cleanups), so merge into the
      // latest storage copy instead of writing our possibly stale one over
      // it. Records the panel removed (bumped epoch) are not resurrected.
      const stored = await chrome.storage.local.get(['records', 'stats', 'recordsEpoch']);
      const merged = { ...(stored.records || {}) };
      for (const rec of Object.values(state.records)) {
        const kept = merged[rec.id];
        if (kept) {
          // Storage wins; only our own oid backfill may fill it in.
          if (!kept.oid && rec.oid) merged[rec.id] = { ...kept, oid: rec.oid };
        } else if (rec.epoch === (stored.recordsEpoch || 0)) {
          merged[rec.id] = rec;
        }
      }
      pruneRecords(merged);
      state.records = merged;
      // The panel owns deleted/blocked/reported (adopt the stored values);
      // captured is ours alone — never let a panel write roll it back.
      const stats = { ...DEFAULT_STATS, ...(stored.stats || {}) };
      stats.captured = Math.max(stats.captured || 0, state.stats.captured || 0);
      state.stats = stats;
      await chrome.storage.local.set({ records: merged, stats });
    }, SAVE_DEBOUNCE_MS);
  }

  // ---------- detection ----------

  function matchRules(item) {
    const text = item.message || '';
    for (const rule of state.rules) {
      if (!rule || rule.on === false || !rule.value) continue;
      if (rule.type === 're') {
        try {
          if (new RegExp(rule.value).test(text)) return true;
        } catch {
          // invalid user regex is skipped, never thrown
        }
      } else if (rule.type === 'uid') {
        if (item.mid && rule.value.split(/\D+/).includes(item.mid)) return true;
      } else if (text.includes(rule.value)) {
        return true;
      }
    }
    return false;
  }

  let uidSeq = 0;

  function ensureUid(el) {
    let uid = el.getAttribute('data-bag-uid');
    if (!uid) {
      uid = 'c' + ++uidSeq + Math.random().toString(36).slice(2, 7);
      el.setAttribute('data-bag-uid', uid);
    }
    return uid;
  }

  function localExtract(unit) {
    const anchors = [];
    for (const a of deepCollect(unit, 'a', new Set(), 0)) {
      const m = String(a.getAttribute('href') || a.href || '').match(SPACE_RE);
      if (!m) continue;
      const text = (a.textContent || '').trim();
      anchors.push({ mid: m[1], isMention: text.startsWith('@'), name: text.replace(/^@+/, '').slice(0, 40) });
    }
    const author = anchors.find((a) => !a.isMention);
    const mid = author ? author.mid : '';
    const uname = author ? author.name : '';
    // Renderer variants may drop the @ glyph (e.g. the 回复 @xx prefix in
    // sub-replies), so any space link to a user other than the comment's
    // author counts as a mention too.
    const mentions = anchors
      .filter((a) => a.isMention || (mid && a.mid !== mid))
      .map((a) => ({ mid: a.mid, name: a.name }))
      .slice(0, 5);
    return {
      uid: unit.getAttribute('data-bag-uid'),
      rpid: unit.getAttribute('data-id') || '',
      mid,
      uname,
      // Shadow hosts report an empty textContent (shadow content is invisible
      // to it), so read the shadow tree's own text for the fallback.
      message: ((unit.shadowRoot || unit).textContent || '').replace(/\s+/g, ' ').trim().slice(0, 400),
      mentions,
      isReply: inRepliesContainer(unit),
    };
  }

  function shouldHide(item) {
    const id = recordIdFor(item);
    if (state.sessionRestored.has(id)) return false;
    if (item.mid && state.whitelist.includes(item.mid)) return false;
    if (state.settings.exemptSelf && item.mid && item.mid === ((state.page && state.page.myMid) || '')) return false;
    // Sub-replies (楼中楼) are exempt from the @-mention filter: their 回复 @xx
    // prefix and manual @s are normal conversation, not the spam pattern the
    // filter targets. Explicit keyword/regex/UID rules still apply to them.
    if (!item.isReply && ((item.mentions && item.mentions.length > 0) || AT_TEXT_RE.test(item.message || ''))) return true;
    return matchRules(item);
  }

  // ---------- hide / unhide ----------

  function hideEl(el) {
    el.style.display = 'none';
    el.dataset.bagHidden = '1';
  }

  function unhideEl(el) {
    el.style.display = '';
    delete el.dataset.bagHidden;
  }

  // The thread card wraps the root comment: hide the card for roots, the
  // renderer itself for sub-replies.
  function findHideTarget(unit) {
    if (unit.classList.contains('reply-item')) return unit;
    let node = unit;
    for (let i = 0; i < 8; i++) {
      const root = node.getRootNode();
      if (!(root instanceof ShadowRoot)) return unit;
      const host = root.host;
      if (!host) return unit;
      if (/^BILI-COMMENT-THREAD/.test(host.tagName)) {
        const primary = root.querySelector('bili-comment-renderer');
        return primary === unit ? host : unit;
      }
      node = host;
    }
    return unit;
  }

  // Sub-replies carry the component-generated 回复 @xx prefix; the @-mention
  // filter must never fire on them. A unit is a reply when it sits inside a
  // replies container in the shadow tree, or is nested in another classic item.
  function inRepliesContainer(unit) {
    // closest() includes the element itself and units may be .reply-item —
    // start from the parent so only real nesting counts.
    const classic = unit.parentElement ? unit.parentElement.closest('.reply-item') : null;
    if (classic) return true;
    let node = unit;
    for (let i = 0; i < 8; i++) {
      const root = node.getRootNode ? node.getRootNode() : null;
      if (!root || !(root instanceof ShadowRoot)) return false;
      const host = root.host;
      if (!host) return false;
      if (/BILI-COMMENT-REPLIES/.test(host.tagName || '')) return true;
      node = host;
    }
    return false;
  }

  // ---------- scan ----------

  function isUnitEl(el) {
    if (UNIT_TAGS.includes(el.tagName || '')) return true;
    return !!(el.classList && el.classList.contains('reply-item'));
  }

  // Units that are themselves a comment (not the wrapping thread card). Only
  // these get rules/records applied: the card's anchor scope covers its whole
  // subtree (replies included) and would wrongly count as root-comment
  // mentions, while findHideTarget() already maps the renderer onto the card.
  function isSelfComment(el) {
    const tag = el.tagName || '';
    if (tag === 'BILI-COMMENT-RENDERER' || tag === 'BILI-COMMENT-REPLY-RENDERER') return true;
    return !!(el.classList && el.classList.contains('reply-item'));
  }

  function collectUnitEls() {
    const all = new Set();
    const root = document.querySelector('#commentapp') || document.querySelector(HOST_SEL) || document;
    deepCollect(root.shadowRoot || root, '*', all, 0);
    for (const el of document.querySelectorAll(CLASSIC_SEL)) all.add(el);
    return [...all].filter(isUnitEl);
  }

  async function scan() {
    if (state.scanBusy) return;
    state.scanBusy = true;
    try {
      if (location.href !== state.url) resetForNavigation();
      if (!state.settings.enabled) {
        applyDisabled();
        return;
      }
      const collected = await probeRequest('BAG_COLLECT', 'BAG_COLLECT_RESULT', PROBE_TIMEOUT_MS);
      if (collected) {
        state.probeAlive = true;
        mergePage(collected.page);
        for (const item of collected.items) state.itemsByUid.set(item.uid, item);
      }
      for (const el of collectUnitEls()) {
        const uid = ensureUid(el);
        const entry = state.units.get(uid);
        if (entry) {
          // Bilibili detaches and reattaches comment subtrees (expand/collapse,
          // list reconciliation). Registration is keyed on the persistent
          // data-bag-uid attribute, so a reattached unit is picked up again;
          // refresh a hide target left dangling by that detach window.
          if (!entry.hideTarget.isConnected) entry.hideTarget = findHideTarget(el);
        } else {
          state.units.set(uid, { unit: el, hideTarget: findHideTarget(el) });
        }
      }
      reevaluate();
    } finally {
      state.scanBusy = false;
    }
  }

  function reevaluate() {
    const nowHidden = new Set();
    let missingRpid = 0;
    let missingMid = 0;
    const freshRecords = [];
    for (const [uid, entry] of [...state.units]) {
      if (!entry.hideTarget.isConnected) {
        state.units.delete(uid);
        continue;
      }
      // Thread cards only wrap the root comment: they are registered so their
      // hide target stays reachable, but they are never evaluated (see
      // isSelfComment).
      if (!isSelfComment(entry.unit)) continue;
      let item = state.itemsByUid.get(uid);
      if (!item || !item.rpid || !item.mid) {
        const probed = item;
        item = localExtract(entry.unit);
        item.isReply = !!(probed && probed.isReply) || !!item.isReply;
        if (probed) {
          item.rpid = item.rpid || probed.rpid || '';
          item.mid = item.mid || probed.mid || '';
          item.message = probed.message || item.message;
          item.uname = probed.uname || item.uname;
          if (!item.mentions.length) item.mentions = probed.mentions || [];
        }
        state.itemsByUid.set(uid, item);
      }
      if (!item.rpid) missingRpid++;
      if (!item.mid) missingMid++;
      // A unit with nothing extracted yet (data still arriving) must not be
      // evaluated: its empty text would let empty-string-matching rules hide
      // it and pollute the records.
      if (!item.rpid && !item.mid && !item.message) continue;
      const id = recordIdFor(item);
      entry.recordId = id;
      const rec = state.records[id];
      const finished = rec && (rec.status === 'deleted' || rec.status === 'blocked');
      const exempt = state.sessionRestored.has(id);
      let hide;
      if (finished) hide = true;
      else if (exempt) hide = false;
      else hide = shouldHide(item);
      if (hide) {
        hideEl(entry.hideTarget);
        nowHidden.add(id);
        if (!rec) {
          const record = makeRecord(item, id);
          state.records[id] = record;
          state.stats.captured++;
          freshRecords.push(record);
        }
      } else {
        unhideEl(entry.hideTarget);
      }
    }
    state.hiddenIds = nowHidden;
    state.missingRpid = missingRpid;
    state.missingMid = missingMid;
    state.unitCount = state.units.size;
    if (freshRecords.length) {
      scheduleSave();
      ensurePageInfo().then(() => {
        let dirty = false;
        for (const record of freshRecords) {
          const live = state.records[record.id];
          if (live && !live.oid && state.page && state.page.aid) {
            live.oid = state.page.aid;
            dirty = true;
          }
        }
        if (dirty) scheduleSave();
      });
    }
    updateChip();
  }

  function applyDisabled() {
    for (const [, entry] of state.units) unhideEl(entry.hideTarget);
    state.hiddenIds.clear();
    updateChip();
  }

  function resetForNavigation() {
    state.url = location.href;
    for (const [, entry] of state.units) unhideEl(entry.hideTarget);
    state.units.clear();
    state.itemsByUid.clear();
    state.sessionRestored.clear();
    state.hiddenIds.clear();
    state.page = null;
    updateChip();
    ensurePageInfo();
  }

  // ---------- chip ----------

  function updateChip() {
    const count = state.hiddenIds.size;
    if (!count) {
      if (state.chip) state.chip.classList.remove('bag-chip-on');
      return;
    }
    const chip = ensureChip();
    if (!chip) return;
    chip.textContent = `🛡 At Guard · 已隐藏 ${count} 条评论（含@） · 点击管理`;
    chip.classList.add('bag-chip-on');
  }

  function ensureChip() {
    if (state.chip && state.chip.isConnected) return state.chip;
    const host = document.querySelector(HOST_SEL) || document.querySelector('#commentapp');
    if (!host || !host.parentElement) return null;
    const chip = document.createElement('div');
    chip.className = 'bag-chip';
    chip.title = 'Bilibili At Guard';
    chip.addEventListener('click', () => {
      try {
        chrome.runtime.sendMessage({ type: 'BAG_OPEN_PANEL' }, () => void chrome.runtime.lastError);
      } catch {
        // extension context invalidated mid-session
      }
    });
    host.parentElement.insertBefore(chip, host);
    state.chip = chip;
    return chip;
  }

  // ---------- storage sync ----------

  function onStorageChanged(changes, area) {
    if (area !== 'local') return;
    if (changes.settings) {
      state.settings = { ...DEFAULT_SETTINGS, ...(changes.settings.newValue || {}) };
      if (!state.settings.enabled) applyDisabled();
      else scan();
    }
    if (changes.rules) state.rules = changes.rules.newValue || [];
    if (changes.whitelist) {
      state.whitelist = changes.whitelist.newValue || [];
      reevaluate();
    }
    if (changes.recordsEpoch) {
      // Adopted BEFORE the records branch below: any record created while
      // handling this event must carry the new epoch, or scheduleSave's
      // merge would drop it and the next scan would re-capture (double
      // counting). No memory filtering here — every epoch bump writes
      // records and recordsEpoch in the same set, so the records branch
      // adopts the post-cleanup value wholesale, and the merge's epoch
      // check is what keeps stale copies from resurrecting removed rows.
      state.recordsEpoch = changes.recordsEpoch.newValue || 0;
    }
    if (changes.records) {
      state.records = changes.records.newValue || {};
      reevaluate();
    }
    if (changes.stats) {
      // The panel owns deleted/blocked/reported (adopt them); captured is
      // ours alone — keep the larger of both instead of rolling back.
      const next = { ...DEFAULT_STATS, ...(changes.stats.newValue || {}) };
      next.captured = Math.max(next.captured || 0, state.stats.captured || 0);
      state.stats = next;
    }
  }

  function onRuntimeMessage(msg, sender, sendResponse) {
    if (!msg || typeof msg.type !== 'string' || !msg.type.startsWith('BAG_')) return false;
    if (msg.type === 'BAG_RESTORE') {
      if (msg.bvid && state.page && state.page.bvid && msg.bvid !== state.page.bvid) {
        sendResponse({ ok: false, mismatch: true });
        return false;
      }
      state.sessionRestored.add(msg.id);
      reevaluate();
      sendResponse({ ok: true });
      return false;
    }
    if (msg.type === 'BAG_API') {
      handleApiCall(msg.call, msg.params || {})
        .then(sendResponse)
        .catch((e) => sendResponse({ code: -1, message: String(e) }));
      return true;
    }
    if (msg.type === 'BAG_PAGE_STATS') {
      sendResponse({
        url: location.href,
        probe: state.probeAlive,
        units: state.unitCount,
        hidden: state.hiddenIds.size,
        missingRpid: state.missingRpid,
        missingMid: state.missingMid,
        bvid: (state.page && state.page.bvid) || urlBvid(),
        aid: (state.page && state.page.aid) || '',
      });
      return false;
    }
    if (msg.type === 'BAG_RESCAN') {
      scan();
      sendResponse({ ok: true });
      return false;
    }
    return false;
  }

  async function getCsrf() {
    const m = document.cookie.match(/(?:^|;\s*)bili_jct=([^;]+)/);
    if (m) return m[1];
    try {
      const res = await chrome.runtime.sendMessage({ type: 'BAG_CSRF' });
      return (res && res.csrf) || '';
    } catch {
      return '';
    }
  }

  // Write APIs must be sent from the page context: bilibili's gateway rejects
  // extension-origin POSTs (no page Referer/Origin) with HTTP 412.
  async function handleApiCall(call, params) {
    const csrf = await getCsrf();
    if (!csrf) return { code: -101, message: '未登录（未读取到 bili_jct），请先登录 bilibili' };
    let url;
    let body;
    if (call === 'del') {
      url = 'https://api.bilibili.com/x/v2/reply/del';
      body = { oid: String(params.oid), type: '1', rpid: String(params.rpid), csrf };
    } else if (call === 'report') {
      url = 'https://api.bilibili.com/x/v2/reply/report';
      body = { oid: String(params.oid), type: '1', rpid: String(params.rpid), reason: String(params.reason || '1'), csrf }; // reason from panel: 1 垃圾广告 / 3 刷屏 / 8 内容不相关
    } else {
      url = 'https://api.bilibili.com/x/relation/modify';
      body = { fid: String(params.mid), act: call === 'unblock' ? '6' : '5', csrf };
    }
    // Bounded so sendResponse always settles even on a dead network — the
    // panel's write op would otherwise hang forever with no feedback.
    const ctrl = new AbortController();
    const timer = setTimeout(() => ctrl.abort(), API_TIMEOUT_MS);
    try {
      const res = await fetch(url, {
        method: 'POST',
        credentials: 'include',
        headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
        body: new URLSearchParams(body).toString(),
        signal: ctrl.signal,
      });
      const data = await res.json().catch(() => null);
      return data || { code: -1, message: `HTTP ${res.status}` };
    } catch (e) {
      return {
        code: -1,
        message: e && e.name === 'AbortError' ? `请求超时（${API_TIMEOUT_MS / 1000}s 无响应）` : String(e),
      };
    } finally {
      clearTimeout(timer);
    }
  }

  // ---------- watchers ----------

  function startWatchers() {
    let debounce = 0;
    const observer = new MutationObserver(() => {
      if (!state.settings.enabled) return;
      clearTimeout(debounce);
      debounce = setTimeout(() => scan(), 500);
    });
    observer.observe(document.body, { childList: true, subtree: true });
    setInterval(() => {
      if (state.settings.enabled && document.visibilityState === 'visible') scan();
    }, SCAN_INTERVAL_MS);
    document.addEventListener('visibilitychange', () => {
      if (document.visibilityState === 'visible') scan();
    });
    chrome.runtime.onMessage.addListener((msg, sender, sendResponse) => onRuntimeMessage(msg, sender, sendResponse));
  }

  async function init() {
    const stored = await chrome.storage.local.get(['settings', 'rules', 'whitelist', 'records', 'stats', 'recordsEpoch']);
    state.settings = { ...DEFAULT_SETTINGS, ...(stored.settings || {}) };
    state.rules = stored.rules || [];
    state.whitelist = stored.whitelist || [];
    state.records = stored.records || {};
    state.recordsEpoch = stored.recordsEpoch || 0;
    state.stats = { ...DEFAULT_STATS, ...(stored.stats || {}) };
    if (!stored.settings) {
      await chrome.storage.local.set({ settings: state.settings, stats: state.stats });
    }
    await ensurePageInfo();
    await scan();
    startWatchers();
  }

  // Registered before init() reads storage so a concurrent write (e.g. the
  // service worker's startup cleanup) still reaches this script's state.
  chrome.storage.onChanged.addListener(onStorageChanged);
  init();
})();
