// ==UserScript==
// @name         Physikomatics — Metrics, Progress & Batch Comparison
// @version      5.3.8
// @description  Embeds chapter metrics & progress bars, auto-captures opened lecture durations, formats lecture duration badges in Xh Ym, adds a sidebar Batch Comparison (25-26 vs 26-27) page, and shares lecture durations through a Firebase database (automatic).
// @namespace    https://portal.physikomatics.com/
// @icon         https://physikomatics.com/physikomatic-symbol.png
// @author       Guy from Karachi
// @match        https://portal.physikomatics.com/*
// @updateURL    https://raw.githubusercontent.com/Sp-the-pero/Physikomatics-Portal-Addons/main/pkm_metrics.user.js
// @downloadURL  https://raw.githubusercontent.com/Sp-the-pero/Physikomatics-Portal-Addons/main/pkm_metrics.user.js
// @grant        GM_xmlhttpRequest
// @grant        GM_registerMenuCommand
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        GM_deleteValue
// @connect      physikomatics-data-cloud-default-rtdb.asia-southeast1.firebasedatabase.app
// @run-at       document-idle
// ==/UserScript==


(() => {
  'use strict';

  const isInvalidUserName = (name) => {
    const clean = String(name || '').replace(/\s+/g, ' ').trim();
    if (!clean || clean.length < 2) return true;
    if (/^unknown$/i.test(clean)) return true;
    if (/^(?:rec_|user_|usr_|id_|uid_|student_)/i.test(clean)) return true;
    if (/_/.test(clean) || /^[a-z0-9_-]{12,}$/i.test(clean)) return true;
    if (/\d{4,}/.test(clean) || !/[a-zA-Z]{2,}/.test(clean)) return true;
    return false;
  };

  const buildNamedInstallKey = (name, device, index = 1) => {
    const cleanName = sanitizeFirebaseKey(name) || 'Unknown';
    const cleanDev = sanitizeFirebaseKey(device) || 'Unknown';
    return index > 1 ? `${cleanName} (${cleanDev} ${index})` : `${cleanName} (${cleanDev})`;
  };

  const isDomInjectionAllowed = () => {
    try {
      if (typeof checkPortalBundleAllowed === 'function') {
        return checkPortalBundleAllowed();
      }
    } catch (_) {}
    return true;
  };

  const STORAGE_KEY = 'physikomatics_chapters_v2';
  const BAR_WIDTH_PX = 250;

  const FIREBASE_DB_URL = 'https://physikomatics-data-cloud-default-rtdb.asia-southeast1.firebasedatabase.app';
  const SYNC_PUSH_DEBOUNCE_MS = 2500;

  // =========================================================================
  // TUNABLE DELAYS (in milliseconds)
  // =========================================================================
  const DELAY_INITIAL_RUN_MS = 600;
  const DELAY_HISTORY_NAV_MS = 900;
  const DELAY_MUTATION_DEBOUNCE_MS = 650;
  const DELAY_HEARTBEAT_ACTIVE_MS = 5 * 60 * 1000; // Active status heartbeat interval (5 min)
  const DELAY_HIDDEN_OFFLINE_GRACE_MS = 5 * 60 * 1000; // Wait 5 min after tab hide before writing Last seen
  // =========================================================================

  let comparisonViewOpen = false;
  const openAccordions = new Set();
  let hasInitializedDefaultAccordion = false;
  let chapterSearchDraft = '';
  let chapterSearchQuery = '';
  let lastKnownUrl = window.location.href;

  // =========================================================================
  // PRIVATE EXTENSION STORAGE HELPERS (zero window.localStorage footprint)
  // =========================================================================
  const gmReadJson = (key, fallback = null) => {
    try {
      if (typeof GM_getValue === 'function') {
        const raw = GM_getValue(key, null);
        if (raw === null || raw === undefined) return fallback;
        return typeof raw === 'string' ? JSON.parse(raw) : raw;
      }
    } catch (_) {}
    return fallback;
  };

  const gmWriteJson = (key, val) => {
    try {
      if (typeof GM_setValue === 'function') {
        GM_setValue(key, JSON.stringify(val));
      }
    } catch (_) {}
  };

  // One-time migration from legacy window.localStorage keys into Tampermonkey storage,
  // then clean up window.localStorage so the webpage sees zero extra keys.
  const migrateLegacyLocalStorage = () => {
    try {
      const legacyStore = window.localStorage.getItem(STORAGE_KEY);
      if (legacyStore && !gmReadJson(STORAGE_KEY, null)) {
        gmWriteJson(STORAGE_KEY, JSON.parse(legacyStore));
      }
      window.localStorage.removeItem(STORAGE_KEY);

      const legacyInstallId = window.localStorage.getItem('physikomatics_install_id_v1');
      if (legacyInstallId && !gmReadJson('physikomatics_install_id_v1', null)) {
        gmWriteJson('physikomatics_install_id_v1', legacyInstallId);
      }
      window.localStorage.removeItem('physikomatics_install_id_v1');
      window.localStorage.removeItem('physikomatics_runner_v1');
      window.localStorage.removeItem('physikomatics_hb_meta_v2');

      if (typeof GM_deleteValue === 'function') {
        GM_deleteValue('physikomatics_hb_meta_v2');
      }
    } catch (_) {}
  };
  migrateLegacyLocalStorage();

  const normalizeKey = (text) => String(text || '').toLowerCase().replace(/\s+/g, ' ').trim();

  // Extract clean text from a DOM element while stripping out any [data-pkm-ui] descendants
  // injected by Script 1 or Script 2 so badges/buttons never pollute titleKey or chapterKey.
  const getCleanElementText = (el) => {
    if (!el) return '';
    if (!el.querySelector || !el.querySelector('[data-pkm-ui]')) {
      return (el.textContent || '').replace(/\s+/g, ' ').trim();
    }
    const clone = el.cloneNode(true);
    clone.querySelectorAll('[data-pkm-ui]').forEach((node) => node.remove());
    return (clone.textContent || '').replace(/\s+/g, ' ').trim();
  };

  // Canonicalize lecture title keys (collapsing minor punctuation/spacing variants like
  // "Lecture - 1" vs "Lecture 1" or "Lec #01" vs "Lec 1") so remote/local keys never double-count.
  const canonicalLectureKey = (text) =>
    normalizeKey(text)
      .replace(/[#:\-–—_|/\\]+/g, ' ')
      .replace(/\b0+(\d+)\b/g, '$1')
      .replace(/\s+/g, ' ')
      .trim();

  const escapeHtml = (str) =>
    String(str || '')
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;');

  // Remove any corrupted/mismatched or ghost duplicate lecture entries (e.g. untimed ghost duplicates
  // created by slightly different title punctuation or stale DOM scrapes).
  const sanitizeStore = (store) => {
    let cleaned = false;

    if (!store.subjects || typeof store.subjects !== 'object') {
      store.subjects = {};
      cleaned = true;
    }

    Object.keys(store.lectures).forEach((lecId) => {
      const lec = store.lectures[lecId];
      if (!lec || !lec.subjectId || !lec.chapterKey || !lec.title) {
        delete store.lectures[lecId];
        cleaned = true;
        return;
      }
      if (lec.recordingsUrl) {
        try {
          const urlChap = new URL(lec.recordingsUrl).searchParams.get('chapter');
          if (urlChap && normalizeKey(urlChap) !== lec.chapterKey) {
            delete store.lectures[lecId];
            cleaned = true;
            return;
          }
        } catch (_) {}
      }
    });

    // Deduplicate ghost lecture entries within the same subject + chapter that share the same
    // canonical title (e.g. "Lecture - 01" vs "Lecture 1"), keeping the timed/completed one.
    const byCanon = new Map();
    Object.entries(store.lectures).forEach(([lecId, lec]) => {
      const canon = `${lec.subjectId}::${lec.chapterKey}::${canonicalLectureKey(lec.title)}`;
      const prev = byCanon.get(canon);
      if (!prev) {
        byCanon.set(canon, { id: lecId, lec });
        return;
      }
      const prevScore = (prev.lec.seconds > 0 ? 4 : 0) + (prev.lec.completed ? 2 : 0) + (prev.lec.recordingsUrl ? 1 : 0);
      const currScore = (lec.seconds > 0 ? 4 : 0) + (lec.completed ? 2 : 0) + (lec.recordingsUrl ? 1 : 0);
      if (currScore > prevScore) {
        prev.lec.completed = Boolean(prev.lec.completed || lec.completed);
        lec.completed = prev.lec.completed;
        delete store.lectures[prev.id];
        byCanon.set(canon, { id: lecId, lec });
      } else {
        prev.lec.completed = Boolean(prev.lec.completed || lec.completed);
        delete store.lectures[lecId];
      }
      cleaned = true;
    });

    // Fix inflated domCount values: if domCount is larger than actual unique lectures
    // or a ghost duplicate leftover, clamp it down immediately on boot.
    const countByChap = new Map();
    const timedCountByChap = new Map();
    Object.values(store.lectures).forEach((lec) => {
      const tk = `${lec.subjectId}::${lec.chapterKey}`;
      countByChap.set(tk, (countByChap.get(tk) || 0) + 1);
      if (typeof lec.seconds === 'number' && lec.seconds > 0) {
        timedCountByChap.set(tk, (timedCountByChap.get(tk) || 0) + 1);
      }
    });

    Object.keys(store.chapterTotals).forEach((tk) => {
      const entry = store.chapterTotals[tk];
      if (!entry || typeof entry.domCount !== 'number' || !(entry.domCount >= 0)) {
        delete store.chapterTotals[tk];
        cleaned = true;
        return;
      }
      const actualCount = countByChap.get(tk) || 0;
      const timedCount = timedCountByChap.get(tk) || 0;
      if (actualCount > 0 && entry.domCount > actualCount && (timedCount === actualCount || entry.domCount >= actualCount * 1.5)) {
        entry.domCount = actualCount;
        cleaned = true;
      }
    });

    return cleaned;
  };

  const loadStore = () => {
    try {
      const data = gmReadJson(STORAGE_KEY, null);
      const store = data && typeof data === 'object'
        ? {
            lectures: data.lectures || {},
            chapterTotals: data.chapterTotals || {},
            subjects: data.subjects || {}
          }
        : { lectures: {}, chapterTotals: {}, subjects: {} };
      if (sanitizeStore(store)) {
        gmWriteJson(STORAGE_KEY, store);
      }
      return store;
    } catch (_) {
      return { lectures: {}, chapterTotals: {}, subjects: {} };
    }
  };

  const saveStore = (store) => {
    gmWriteJson(STORAGE_KEY, store);
    window.dispatchEvent(new CustomEvent('physiko-store-updated'));
    schedulePush();
  };

  const parseColonDuration = (str) => {
    if (!str) return null;
    const m = String(str).trim().match(/\b(\d{1,3}):([0-5]\d)(?::([0-5]\d))\b/) || String(str).trim().match(/\b([0-5]?\d):([0-5]\d)\b/);
    if (!m) return null;
    if (m[3] !== undefined) {
      return Number(m[1]) * 3600 + Number(m[2]) * 60 + Number(m[3]);
    }
    return Number(m[1]) * 60 + Number(m[2]);
  };

  const formatCompactDuration = (sec) => {
    const s = Math.max(0, Math.floor(sec || 0));
    if (s === 0) return '0m';
    const h = Math.floor(s / 3600);
    const m = Math.round((s % 3600) / 60);
    if (h > 0 && m === 60) return `${h + 1}h`;
    return h > 0 ? `${h}h ${m}m` : `${Math.max(1, m)}m`;
  };

  const formatSignedDurationDelta = (deltaSec) => {
    if (!deltaSec) return '0m';
    const sign = deltaSec > 0 ? '+' : '-';
    return `${sign}${formatCompactDuration(Math.abs(deltaSec))}`;
  };

  const getPrimaryColor = () => {
    const candidates = [
      ...document.querySelectorAll('main .bg-primary, main .text-primary, main a[href="/batch"]')
    ];
    for (const el of candidates) {
      const cs = getComputedStyle(el);
      const bg = cs.backgroundColor;
      if (bg && bg !== 'rgba(0, 0, 0, 0)' && bg !== 'transparent' && !bg.includes('0.1')) {
        return bg;
      }
      const fg = cs.color;
      if (fg && fg !== 'rgba(0, 0, 0, 0)' && fg !== 'transparent' && !fg.includes('0.1')) {
        return fg;
      }
    }
    return '#006972';
  };

  const toRgba = (color, alpha) => {
    const m = String(color || '').match(/rgba?\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)/i);
    if (m) return `rgba(${m[1]}, ${m[2]}, ${m[3]}, ${alpha})`;
    const hex = String(color || '').trim().match(/^#([0-9a-f]{6})$/i);
    if (hex) {
      const n = parseInt(hex[1], 16);
      return `rgba(${(n >> 16) & 255}, ${(n >> 8) & 255}, ${n & 255}, ${alpha})`;
    }
    return `rgba(0, 105, 114, ${alpha})`;
  };

  const isDarkThemeActive = () => {
    const t = getPortalTheme().toLowerCase();
    if (t === 'dark') return true;
    if (t === 'light') return false;
    return document.documentElement.classList.contains('dark') ||
      document.body?.classList.contains('dark') ||
      document.documentElement.getAttribute('data-theme') === 'dark';
  };

  const getComparisonPalette = (primary) => {
    const dark = isDarkThemeActive();
    const accent = primary;
    return dark
      ? {
          dark: true,
          accent,
          cardBg: '#161b22',
          subtleBg: '#1f2630',
          headerBg: '#1c222b',
          rowCommonBg: '#161b22',
          rowAltBg: '#13171d',
          rowHoverBg: '#222a36',
          toggleHoverBg: '#26303d',
          border: '#2d3748',
          rowBorder: '#242c38',
          textPrimary: '#f3f4f6',
          textSecondary: '#d1d5db',
          textMuted: '#9ca3af',
          pillBg: '#222a36',
          pillBorder: '#374151',
          inputBg: '#161b22',
          deltaShortBg: 'rgba(16, 185, 129, 0.14)',
          deltaShortFg: '#34d399',
          deltaShortBorder: 'rgba(52, 211, 153, 0.3)',
          deltaLongBg: 'rgba(245, 158, 11, 0.14)',
          deltaLongFg: '#fbbf24',
          deltaLongBorder: 'rgba(251, 191, 36, 0.3)',
          deltaNeutralBg: '#222a36',
          deltaNeutralFg: '#9ca3af',
          deltaNeutralBorder: '#374151'
        }
      : {
          dark: false,
          accent,
          cardBg: '#ffffff',
          subtleBg: '#f8fafc',
          headerBg: '#f8fafc',
          rowCommonBg: '#ffffff',
          rowAltBg: '#fafbfc',
          rowHoverBg: '#f8fafc',
          toggleHoverBg: '#f1f5f9',
          border: '#e5e7eb',
          rowBorder: '#f1f5f9',
          textPrimary: '#111827',
          textSecondary: '#374151',
          textMuted: '#6b7280',
          pillBg: '#f3f4f6',
          pillBorder: '#e5e7eb',
          inputBg: '#ffffff',
          deltaShortBg: '#ecfdf5',
          deltaShortFg: '#047857',
          deltaShortBorder: '#a7f3d0',
          deltaLongBg: '#fffbeb',
          deltaLongFg: '#b45309',
          deltaLongBorder: '#fde68a',
          deltaNeutralBg: '#f3f4f6',
          deltaNeutralFg: '#4b5563',
          deltaNeutralBorder: '#e5e7eb'
        };
  };

  const getSubjectId = () => {
    const match = window.location.pathname.match(/subject\/([^/]+)/);
    return match ? match[1] : 'default-subject';
  };

  const getChapterIdFromUrl = () => {
    const match = window.location.pathname.match(/chapter\/([^/]+)/);
    return match ? match[1] : null;
  };

  const getChapterNameFromUrl = () => {
    const ch = new URLSearchParams(window.location.search).get('chapter');
    return ch ? ch.replace(/\s+/g, ' ').trim() : null;
  };

  const isSingleLectureView = () => /\/recordings\/[^/?#]+/.test(window.location.pathname);

  const isRecordingsListView = () => window.location.pathname.includes('/recordings') && !isSingleLectureView();

  const extractYtId = (src) => {
    if (!src) return null;
    const m = String(src).match(/(?:embed\/|v=|youtu\.be\/)([A-Za-z0-9_-]{11})/);
    return m ? m[1] : null;
  };

  const parseSubjectMeta = (rawTitle, sectionHint = '') => {
    const title = String(rawTitle || '').replace(/^Batch\s*-\s*/i, '').replace(/\s+/g, ' ').trim();
    let batchYear = null;
    if (/25\s*[-/]\s*26/.test(title) || /\b2025\b/.test(title)) {
      batchYear = '25-26';
    } else if (/26\s*[-/]\s*27/.test(title) || /\b2026\b/.test(title)) {
      batchYear = '26-27';
    } else if (/old/i.test(sectionHint)) {
      batchYear = '25-26';
    } else if (/current/i.test(sectionHint)) {
      batchYear = '26-27';
    }

    const baseTitle = title
      .replace(/\([^)]*(?:25\s*[-/]\s*26|26\s*[-/]\s*27|recording)[^)]*\)/gi, '')
      .replace(/\b(?:25\s*[-/]\s*26|26\s*[-/]\s*27)\b/gi, '')
      .replace(/\s+/g, ' ')
      .trim();

    return {
      title,
      baseTitle: baseTitle || title,
      baseKey: normalizeKey(baseTitle || title),
      batchYear
    };
  };

  const syncSubjectMetadata = (store) => {
    if (!store.subjects) store.subjects = {};
    let changed = false;

    const subjectId = getSubjectId();
    if (subjectId && subjectId !== 'default-subject') {
      const qsTitle = new URLSearchParams(window.location.search).get('title') ||
        new URLSearchParams(window.location.search).get('subject') || '';
      const h1Title = !window.location.pathname.includes('/recordings')
        ? (document.querySelector('main h1')?.textContent || '')
        : '';
      const rawTitle = (qsTitle || h1Title).replace(/\s+/g, ' ').trim();

      if (rawTitle) {
        const meta = parseSubjectMeta(rawTitle);
        const prev = store.subjects[subjectId] || {};
        const resolvedBatchYear = meta.batchYear || prev.batchYear || null;
        // Never overwrite a specific title like "Maths by Sir Aftab (25-26)" with a generic H1 "Maths by Sir Aftab"
        const resolvedTitle = (!meta.batchYear && prev.batchYear && prev.title)
          ? prev.title
          : meta.title;
        const resolvedBaseTitle = (!meta.batchYear && prev.batchYear && prev.baseTitle)
          ? prev.baseTitle
          : meta.baseTitle;
        const resolvedBaseKey = (!meta.batchYear && prev.batchYear && prev.baseKey)
          ? prev.baseKey
          : meta.baseKey;

        const next = {
          subjectId,
          title: resolvedTitle,
          baseTitle: resolvedBaseTitle,
          baseKey: resolvedBaseKey,
          batchYear: resolvedBatchYear,
          category: prev.category || null,
          url: window.location.pathname.includes('/recordings') ? (prev.url || null) : window.location.href
        };

        if (
          prev.title !== next.title ||
          prev.baseKey !== next.baseKey ||
          prev.batchYear !== next.batchYear ||
          prev.url !== next.url
        ) {
          store.subjects[subjectId] = next;
          changed = true;
        }
      }
    }

    if (window.location.pathname === '/batch' || window.location.pathname.startsWith('/batch/')) {
      const collapseItems = [...document.querySelectorAll('main .ant-collapse-item')];
      collapseItems.forEach((item) => {
        const category = item.querySelector('.ant-collapse-header strong')?.textContent?.replace(/\s+/g, ' ').trim() || null;
        if (!category) return;
        const sections = [...item.querySelectorAll('.py-1')];
        sections.forEach((sec) => {
          const sectionHint = sec.querySelector('.mb-1 strong')?.textContent?.trim() || '';
          const rows = [...sec.querySelectorAll('li.ant-list-item')];
          rows.forEach((li) => {
            const title = li.querySelector('h4 strong')?.textContent?.replace(/\s+/g, ' ').trim();
            if (!title) return;
            const meta = parseSubjectMeta(title, sectionHint);
            const href = li.querySelector('a[href*="/subject/"]')?.getAttribute('href') || '';
            const hrefSidMatch = href.match(/subject\/([^/?#]+)/);
            const hrefSid = hrefSidMatch ? hrefSidMatch[1] : null;

            Object.values(store.subjects).forEach((sub) => {
              const idMatch = hrefSid && sub.subjectId === hrefSid;
              const titleMatch = normalizeKey(sub.title) === normalizeKey(meta.title) ||
                (sub.baseKey === meta.baseKey && meta.batchYear && sub.batchYear === meta.batchYear);

              if (idMatch || titleMatch) {
                if (sub.category !== category) {
                  sub.category = category;
                  changed = true;
                }
                if (meta.batchYear && !sub.batchYear) {
                  sub.batchYear = meta.batchYear;
                  changed = true;
                }
                if (meta.batchYear && !/\b(?:25\s*[-/]\s*26|26\s*[-/]\s*27)\b/.test(sub.title)) {
                  sub.title = `${meta.baseTitle} (${meta.batchYear})`;
                  sub.baseTitle = meta.baseTitle;
                  sub.baseKey = meta.baseKey;
                  changed = true;
                }
              }
            });
          });
        });
      });
    }

    return changed;
  };

  // =========================================================================
  // 1. RECORDINGS LIST EXTRACTION & LECTURE CARD BADGES
  // =========================================================================
  const getLectureCards = () => {
    return [...document.querySelectorAll('main .ant-card')].filter((card) => {
      if (card.closest('[data-pkm-ui]')) return false;
      if (card.querySelector('.ant-card:not([data-pkm-ui])')) return false;
      return Boolean(card.querySelector('span[title] strong, span[title]') || /Topics Covered:/i.test(getCleanElementText(card)));
    });
  };

  const findNativeDurationBadge = (card) => {
    const marked = card.querySelector('[data-pkm-metrics-native-badge="1"]');
    if (marked) return marked;

    const clockIcon = card.querySelector('[aria-label="clock-circle"]');
    if (clockIcon && !clockIcon.closest('[data-pkm-ui]')) {
      return clockIcon.closest('span.inline-flex') || clockIcon.closest('span') || clockIcon.parentElement;
    }

    const spans = [...card.querySelectorAll('span')];
    for (const sp of spans) {
      if (sp.closest('[data-pkm-ui]') || sp.closest('.pkm-m-card-duration') || sp.closest('.pkm-m-done-wrap')) continue;
      if (sp.querySelector('span')) continue;
      const txt = sp.textContent.trim();
      if (/^\d{1,3}:[0-5]\d(?::[0-5]\d)?$/.test(txt)) {
        return sp.parentElement?.tagName === 'SPAN' ? sp.parentElement : sp;
      }
    }
    return null;
  };

  const applyPillStyles = (el) => {
    const dark = isDarkThemeActive();
    const accent = getPrimaryColor();
    el.style.display = 'inline-flex';
    el.style.alignItems = 'center';
    el.style.gap = '4px';
    el.style.padding = '1px 7px';
    el.style.borderRadius = '9999px';
    el.style.fontSize = '11px';
    el.style.fontWeight = '600';
    el.style.backgroundColor = toRgba(accent, dark ? 0.18 : 0.12);
    el.style.color = accent;
    el.style.border = `1px solid ${toRgba(accent, dark ? 0.35 : 0.28)}`;
    el.style.fontVariantNumeric = 'tabular-nums';
  };

  const renderCardDurationBadge = (card, seconds) => {
    const nativeBadge = findNativeDurationBadge(card);
    if (nativeBadge) {
      card.querySelector('.pkm-m-card-duration')?.remove();
      card.querySelector('.pkm-m-card-dot')?.remove();

      if (!nativeBadge.dataset.pkmMetricsRawDur) {
        nativeBadge.dataset.pkmMetricsRawDur = nativeBadge.textContent.trim();
      }
      nativeBadge.dataset.pkmMetricsNativeBadge = '1';
      nativeBadge.dataset.pkmUi = '1';

      const rawSec = parseColonDuration(nativeBadge.dataset.pkmMetricsRawDur) || seconds;
      if (rawSec && rawSec > 0) {
        const compact = formatCompactDuration(rawSec);
        applyPillStyles(nativeBadge);

        const textNodes = [];
        const walker = document.createTreeWalker(nativeBadge, NodeFilter.SHOW_TEXT);
        let n;
        while ((n = walker.nextNode())) {
          if (n.nodeValue && n.nodeValue.trim()) textNodes.push(n);
        }
        if (textNodes.length > 0) {
          textNodes[textNodes.length - 1].nodeValue = compact;
        } else {
          nativeBadge.textContent = compact;
        }
      }
      return;
    }

    if (typeof seconds !== 'number' || seconds <= 0) return;

    const metaRow = card.querySelector('.mt-2.flex.flex-wrap.items-center') ||
      card.querySelector('.min-w-0.flex-1 > div:last-child');
    if (!metaRow) return;

    const label = formatCompactDuration(seconds);
    let badge = card.querySelector('.pkm-m-card-duration');
    if (!badge) {
      const dot = document.createElement('span');
      dot.className = 'h-1 w-1 rounded-full pkm-m-card-dot';
      dot.dataset.pkmUi = '1';
      dot.dataset.pkmMetrics = '1';
      dot.style.backgroundColor = 'rgb(217, 217, 217)';

      badge = document.createElement('span');
      badge.className = 'pkm-m-card-duration';
      badge.dataset.pkmUi = '1';
      badge.dataset.pkmMetrics = '1';
      badge.innerHTML = `
        <svg viewBox="64 64 896 896" width="11" height="11" fill="currentColor" aria-hidden="true">
          <path d="M512 64C264.6 64 64 264.6 64 512s200.6 448 448 448 448-200.6 448-448S759.4 64 512 64zm0 820c-205.4 0-372-166.6-372-372s166.6-372 372-372 372 166.6 372 372-166.6 372-372 372z"></path>
          <path d="M686.7 638.6L544.1 535.5V288c0-4.4-3.6-8-8-8H488c-4.4 0-8 3.6-8 8v275.4c0 2.6 1.2 5 3.3 6.5l165.4 120.6c3.6 2.6 8.6 1.8 11.2-1.7l28.6-39c2.6-3.7 1.8-8.7-1.8-11.2z"></path>
        </svg>
        <span class="pkm-m-dur-text"></span>
      `;
      metaRow.appendChild(dot);
      metaRow.appendChild(badge);
    }

    applyPillStyles(badge);
    const txtEl = badge.querySelector('.pkm-m-dur-text');
    if (txtEl && txtEl.textContent !== label) {
      txtEl.textContent = label;
    }
  };

  const attachDoneToggle = (card, lectureId, store) => {
    const dark = isDarkThemeActive();
    const primary = getPrimaryColor();
    const row = card.querySelector('.ant-card-body > .flex') || card.querySelector('.ant-card-body');
    if (!row) return;

    let label = [...row.children].find((el) => el.dataset?.pkmMetricsDone === '1');
    let cb = label?.querySelector('input[type="checkbox"]');

    if (!label) {
      label = document.createElement('label');
      label.className = 'pkm-m-done-wrap';
      label.dataset.pkmUi = '1';
      label.dataset.pkmMetrics = '1';
      label.dataset.pkmMetricsDone = '1';
      label.style.cssText = `display:inline-flex;align-items:center;gap:5px;margin-left:auto;font-size:12px;color:${dark ? '#d1d5db' : '#4b5563'};cursor:pointer;user-select:none;flex-shrink:0;`;

      cb = document.createElement('input');
      cb.type = 'checkbox';
      cb.style.cssText = `cursor:pointer;accent-color:${primary};margin:0;`;

      const txt = document.createElement('span');
      txt.textContent = 'Completed';

      label.addEventListener('click', (e) => e.stopPropagation());
      cb.addEventListener('change', (e) => {
        e.stopPropagation();
        const latest = loadStore();
        const currentId = cb.dataset.lectureId;
        if (currentId && latest.lectures[currentId]) {
          latest.lectures[currentId].completed = cb.checked;
          saveStore(latest);
          renderChapterMetrics(latest);
        }
      });

      label.appendChild(cb);
      label.appendChild(txt);
      row.appendChild(label);
    }

    label.style.color = dark ? '#d1d5db' : '#4b5563';
    cb.dataset.lectureId = lectureId;
    cb.style.accentColor = primary;
    cb.checked = Boolean(store.lectures[lectureId]?.completed);
  };

  const syncRecordingsList = (store) => {
    if (!isRecordingsListView()) return false;

    const subjectId = getSubjectId();
    const chapterId = getChapterIdFromUrl() || 'unknown-chapter';
    const chapterName = getChapterNameFromUrl() || 'Chapter';
    const chapterKey = normalizeKey(chapterName);

    const cards = getLectureCards();
    if (!cards.length) return false;

    let changed = false;
    const totalKey = `${subjectId}::${chapterKey}`;
    const prevTotal = store.chapterTotals[totalKey];
    if (!prevTotal || prevTotal.domCount !== cards.length || prevTotal.chapterName !== chapterName) {
      store.chapterTotals[totalKey] = {
        subjectId,
        chapterId,
        chapterKey,
        chapterName,
        domCount: cards.length
      };
      changed = true;
    }

    const activeIds = new Set();
    const activeCanonKeys = new Set();

    cards.forEach((card, idx) => {
      const titleEl = card.querySelector('span[title] strong') || card.querySelector('span[title]');
      const title = (getCleanElementText(titleEl) || titleEl?.getAttribute('title') || `Lecture ${idx + 1}`).replace(/\s+/g, ' ').trim();
      const titleKey = normalizeKey(title);
      const canonTitle = canonicalLectureKey(title);

      const badgeEl = findNativeDurationBadge(card);
      const rawBadgeText = badgeEl ? (badgeEl.dataset.pkmMetricsRawDur || badgeEl.textContent.trim()) : '';
      const domSeconds = parseColonDuration(rawBadgeText);

      const id = `${subjectId}::${chapterKey}::${titleKey}`;
      activeIds.add(id);
      activeCanonKeys.add(canonTitle);

      // Inherit seconds/completed from any canonical-match sibling before removing ghost duplicates
      let prev = store.lectures[id];
      if (!prev) {
        const aliasEntry = Object.values(store.lectures).find(
          (l) => l && l.subjectId === subjectId && l.chapterKey === chapterKey && canonicalLectureKey(l.title) === canonTitle
        );
        prev = aliasEntry || {};
      }

      const finalSeconds = typeof prev.seconds === 'number' && prev.seconds > 0
        ? prev.seconds
        : (domSeconds && domSeconds > 0 ? domSeconds : null);

      const next = {
        id,
        subjectId,
        chapterId,
        chapterKey,
        chapterName,
        title,
        titleKey,
        seconds: finalSeconds,
        completed: Boolean(prev.completed),
        ytId: prev.ytId || null,
        recordingsUrl: window.location.href
      };

      if (
        !store.lectures[id] ||
        prev.seconds !== next.seconds ||
        prev.chapterName !== next.chapterName ||
        prev.chapterId !== next.chapterId ||
        prev.recordingsUrl !== next.recordingsUrl
      ) {
        changed = true;
      }

      store.lectures[id] = next;
      if (isDomInjectionAllowed()) {
        attachDoneToggle(card, next.id, store);
        renderCardDurationBadge(card, finalSeconds);
      }
    });

    // Purge any ghost/stale lecture entries for this chapter not present on the live page
    Object.keys(store.lectures).forEach((existingId) => {
      const lec = store.lectures[existingId];
      if (lec && lec.subjectId === subjectId && lec.chapterKey === chapterKey && !activeIds.has(existingId)) {
        delete store.lectures[existingId];
        changed = true;
      }
    });

    return changed;
  };

  // =========================================================================
  // 2. YOUTUBE DURATION CAPTURE ON OPENED LECTURE PAGES
  // =========================================================================
  const getOpenedLectureTitleCandidates = () => {
    const headings = [...document.querySelectorAll('main h1, main h2, main h3, main h4, main h5, main .ant-typography')]
      .map((el) => normalizeKey(el.textContent || ''))
      .filter((t) => t && t.length >= 2 && t !== 'recordings' && t !== 'batch');
    return [...new Set(headings)];
  };

  const matchOpenedLecture = (lec, subjectId, chapterKey, titleCandidates, ytId = null) => {
    if (lec.subjectId !== subjectId) return false;
    if (ytId && lec.ytId && lec.ytId === ytId) return true;
    if (chapterKey && lec.chapterKey !== chapterKey) return false;
    if (!titleCandidates.length) return false;
    return titleCandidates.some(
      (cand) => lec.titleKey === cand || cand.includes(lec.titleKey) || lec.titleKey.includes(cand)
    );
  };

  const probeOpenedLectureEmbeds = (store) => {
    const subjectId = getSubjectId();
    const chapterName = getChapterNameFromUrl();
    const chapterKey = chapterName ? normalizeKey(chapterName) : null;
    const titleCandidates = getOpenedLectureTitleCandidates();
    const iframes = [...document.querySelectorAll('iframe[src*="youtube.com/embed"], iframe[src*="youtube-nocookie.com/embed"]')];

    let changed = false;

    iframes.forEach((iframe, idx) => {
      const ytId = extractYtId(iframe.src);
      if (!ytId) return;

      // Ensure enablejsapi=1 is present on the YouTube embed URL so postMessage getDuration works reliably
      try {
        const u = new URL(iframe.src);
        if (u.searchParams.get('enablejsapi') !== '1') {
          u.searchParams.set('enablejsapi', '1');
          u.searchParams.set('origin', window.location.origin);
          iframe.src = u.toString();
        }
      } catch (_) {}

      Object.values(store.lectures).forEach((lec) => {
        if (matchOpenedLecture(lec, subjectId, chapterKey, titleCandidates, ytId) && lec.ytId !== ytId) {
          lec.ytId = ytId;
          changed = true;
        }
      });

      const frameId = iframe.id || `physiko-yt-${idx}`;
      if (!iframe.id) iframe.id = frameId;

      try {
        iframe.contentWindow?.postMessage(JSON.stringify({ event: 'listening', id: frameId, channel: 'widget' }), '*');
        iframe.contentWindow?.postMessage(JSON.stringify({ event: 'command', func: 'getDuration', args: [], id: frameId, channel: 'widget' }), '*');
      } catch (_) {}
    });

    return changed;
  };

  // Actively poll YouTube embeds while viewing a single lecture until duration is captured
  setInterval(() => {
    if (!isSingleLectureView()) return;
    const store = loadStore();
    if (probeOpenedLectureEmbeds(store)) {
      saveStore(store);
    }
  }, 1200);

  window.addEventListener('message', (event) => {
    if (!event.origin || !event.origin.includes('youtube')) return;
    let payload = event.data;
    if (typeof payload === 'string') {
      try { payload = JSON.parse(payload); } catch (_) { return; }
    }
    if (!payload || typeof payload !== 'object') return;

    const dur = payload.info?.duration ?? payload.duration;
    const msgYtId = payload.info?.videoData?.video_id || null;

    if (typeof dur === 'number' && Number.isFinite(dur) && dur > 10) {
      const sec = Math.round(dur);
      const store = loadStore();
      const subjectId = getSubjectId();
      const chapterName = getChapterNameFromUrl();
      const chapterKey = chapterName ? normalizeKey(chapterName) : null;
      const titleCandidates = getOpenedLectureTitleCandidates();

      // Also grab ytId from any currently mounted iframe on the page
      const pageYtIds = [...document.querySelectorAll('iframe[src*="youtube.com/embed"], iframe[src*="youtube-nocookie.com/embed"]')]
        .map((f) => extractYtId(f.src))
        .filter(Boolean);
      const activeYtId = msgYtId || pageYtIds[0] || null;

      let updated = false;
      Object.values(store.lectures).forEach((lec) => {
        if (matchOpenedLecture(lec, subjectId, chapterKey, titleCandidates, activeYtId)) {
          if (activeYtId && lec.ytId !== activeYtId) {
            lec.ytId = activeYtId;
            updated = true;
          }
          if (lec.seconds !== sec) {
            lec.seconds = sec;
            updated = true;
          }
        }
      });

      // Fallback: if we're on a single-lecture page in a known subject+chapter and only 1 lecture
      // in that chapter is missing duration (or matches the single lecture page), assign it
      if (!updated && isSingleLectureView() && subjectId !== 'default-subject' && chapterKey) {
        const chapLecs = Object.values(store.lectures).filter(
          (l) => l.subjectId === subjectId && l.chapterKey === chapterKey
        );
        const untimed = chapLecs.filter((l) => !(l.seconds > 0));
        if (untimed.length === 1) {
          untimed[0].seconds = sec;
          if (activeYtId) untimed[0].ytId = activeYtId;
          updated = true;
        }
      }

      if (updated) {
        saveStore(store);
        if (!comparisonViewOpen) {
          renderChapterMetrics(store);
          syncRecordingsList(store);
        }
      }
    }
  });

  // =========================================================================
  // 3. CHAPTER METRICS & PROGRESS BARS
  // =========================================================================
  const findChapterRows = () => {
    if (comparisonViewOpen) return [];
    const panel = document.querySelector('[id*="-panel-chapters"]') || document.querySelector('main');
    if (!panel) return [];
    return [...panel.querySelectorAll('h5.ant-typography')]
      .filter((h5) => !h5.closest('[data-pkm-ui]'))
      .map((h5) => h5.closest('.border-b') || h5.closest('.ant-card > .ant-card-body > div') || h5.parentElement?.parentElement)
      .filter(Boolean);
  };

  const renderChapterMetrics = (store) => {
    if (!isDomInjectionAllowed()) return;
    if (comparisonViewOpen) return;
    const subjectId = getSubjectId();
    const chapterRows = findChapterRows();
    if (!chapterRows.length) return;

    const dark = isDarkThemeActive();
    const primaryColor = getPrimaryColor();
    const textColor = dark ? '#e5e7eb' : '#374151';
    const dotColor = dark ? '#6b7280' : '#9ca3af';
    const trackColor = dark ? '#2a323d' : '#e5e7eb';
    const untimedBg = dark ? '#1f2630' : '#f3f4f6';
    const untimedFg = dark ? '#d1d5db' : '#374151';
    const untimedBorder = dark ? '#374151' : '#d1d5db';
    const badgeBg = toRgba(primaryColor, dark ? 0.18 : 0.12);
    const badgeBorder = toRgba(primaryColor, dark ? 0.35 : 0.28);

    const statsByChapter = new Map();
    const seenCanonByChapter = new Map();
    Object.values(store.lectures).forEach((lec) => {
      if (lec.subjectId !== subjectId) return;
      const key = lec.chapterKey;
      if (!statsByChapter.has(key)) {
        statsByChapter.set(key, {
          seenCount: 0,
          completed: 0,
          totalSec: 0,
          doneSec: 0,
          timedCount: 0
        });
        seenCanonByChapter.set(key, new Set());
      }
      const canon = canonicalLectureKey(lec.title);
      const chapSet = seenCanonByChapter.get(key);
      if (chapSet.has(canon)) return;
      chapSet.add(canon);

      const st = statsByChapter.get(key);
      st.seenCount += 1;
      if (lec.completed) st.completed += 1;
      if (typeof lec.seconds === 'number' && lec.seconds > 0) {
        st.totalSec += lec.seconds;
        st.timedCount += 1;
        if (lec.completed) st.doneSec += lec.seconds;
      }
    });

    chapterRows.forEach((row) => {
      const titleEl = row.querySelector('h5.ant-typography');
      if (!titleEl) return;

      row.querySelector('.pkm-m-chapter-meta')?.remove();

      const headerRow = titleEl.closest('.flex.items-center') || row.querySelector('.group.flex.items-center') || row.firstElementChild;
      if (!headerRow) return;

      const titleFontSize = getComputedStyle(titleEl).fontSize || '16px';
      const titlePx = parseFloat(titleFontSize) || 16;
      const metricFontSize = `${Math.max(12, Math.min(titlePx, Math.round(titlePx * 0.9)))}px`;

      const chapterTitle = getCleanElementText(titleEl);
      const key = normalizeKey(chapterTitle);
      const st = statsByChapter.get(key) || {
        seenCount: 0,
        completed: 0,
        totalSec: 0,
        doneSec: 0,
        timedCount: 0
      };

      const metaTotalInfo = store.chapterTotals[`${subjectId}::${key}`];
      const expectedTotal = Math.max(st.seenCount, Number(metaTotalInfo?.domCount) || 0);
      const allDurationsKnown = expectedTotal > 0 && st.timedCount === expectedTotal;

      const infoCol = titleEl.parentElement;
      if (infoCol) {
        const metaFlexRow = [...infoCol.children].find((el) =>
          el !== titleEl &&
          !el.dataset?.pkmMetricsBadgeRow &&
          !el.dataset?.pkmUi &&
          /topic/i.test(getCleanElementText(el))
        );

        const targetContainer = metaFlexRow || infoCol;
        if (metaFlexRow) {
          [...metaFlexRow.children].forEach((child) => {
            if (child.dataset?.pkmMetricsBadgeRow === '1' || child.dataset?.pkmUi === '1') return;
            if (/chapter\s*level\s*qs/i.test(child.textContent || '')) {
              child.style.display = 'none';
            }
          });
          metaFlexRow.style.display = 'flex';
          metaFlexRow.style.flexWrap = 'wrap';
          metaFlexRow.style.alignItems = 'center';
          metaFlexRow.style.columnGap = '12px';
          metaFlexRow.style.rowGap = '4px';
        }

        const totalLecBadge = expectedTotal > 0 ? `${expectedTotal} Lectures` : '0 Lectures';
        const totalTimeBadge = allDurationsKnown
          ? `Total: ${formatCompactDuration(st.totalSec)}`
          : (expectedTotal > 0 ? `Timed: ${st.timedCount}/${expectedTotal}` : 'Total: —');

        let badgeWrap = [...targetContainer.children].find((el) => el.dataset?.pkmMetricsBadgeRow === '1');
        if (!badgeWrap) {
          badgeWrap = document.createElement('span');
          badgeWrap.className = 'pkm-m-badge-row';
          badgeWrap.dataset.pkmUi = '1';
          badgeWrap.dataset.pkmMetrics = '1';
          badgeWrap.dataset.pkmMetricsBadgeRow = '1';
          badgeWrap.style.cssText = metaFlexRow
            ? 'display:inline-flex;flex-wrap:wrap;align-items:center;gap:6px;margin-left:2px;'
            : 'display:inline-flex;flex-wrap:wrap;align-items:center;gap:6px;margin-top:4px;';
          targetContainer.appendChild(badgeWrap);
        }

        badgeWrap.innerHTML = `
          <span style="display:inline-flex;align-items:center;padding:2px 8px;border-radius:9999px;font-size:11.5px;font-weight:700;background-color:${badgeBg};color:${primaryColor};border:1px solid ${badgeBorder};">${totalLecBadge}</span>
          <span style="display:inline-flex;align-items:center;padding:2px 8px;border-radius:9999px;font-size:11.5px;font-weight:700;background-color:${allDurationsKnown ? badgeBg : untimedBg};color:${allDurationsKnown ? primaryColor : untimedFg};border:1px solid ${allDurationsKnown ? badgeBorder : untimedBorder};">${totalTimeBadge}</span>
        `;
      }

      let rightSlot = [...headerRow.children].find((el) => el.dataset?.pkmMetricsRightSlot === '1');
      if (!rightSlot) {
        rightSlot = document.createElement('div');
        rightSlot.className = 'pkm-m-right-slot';
        rightSlot.dataset.pkmUi = '1';
        rightSlot.dataset.pkmMetrics = '1';
        rightSlot.dataset.pkmMetricsRightSlot = '1';
        headerRow.appendChild(rightSlot);
      }

      rightSlot.style.cssText = `
        margin-left: auto;
        width: ${BAR_WIDTH_PX}px;
        min-width: ${BAR_WIDTH_PX}px;
        max-width: ${BAR_WIDTH_PX}px;
        display: flex;
        flex-direction: column;
        align-items: stretch;
        justify-content: center;
        gap: 6px;
        flex-shrink: 0;
      `;

      const pct = expectedTotal > 0 ? Math.round((st.completed / expectedTotal) * 100) : 0;
      const lecCol = `${String(st.completed).padStart(2, '0')}/${String(expectedTotal).padStart(2, '0')} lec`;
      const durCol = allDurationsKnown
        ? `${formatCompactDuration(st.doneSec)} / ${formatCompactDuration(st.totalSec)}`
        : `${String(st.timedCount).padStart(2, '0')}/${String(expectedTotal).padStart(2, '0')} timed`;
      const pctCol = `${String(pct).padStart(3, ' ')}%`.replace(/ /g, '&nbsp;');

      rightSlot.innerHTML = `
        <div style="display:grid;grid-template-columns:62px 12px 1fr 12px 38px;align-items:center;font-size:${metricFontSize};line-height:1.25;font-weight:500;color:${textColor};white-space:nowrap;font-variant-numeric:tabular-nums;">
          <span style="text-align:left;">${lecCol}</span>
          <span style="text-align:center;color:${dotColor};">·</span>
          <span style="text-align:center;" title="${allDurationsKnown ? 'Complete chapter duration' : 'Open remaining lectures to fetch full chapter duration'}">${durCol}</span>
          <span style="text-align:center;color:${dotColor};">·</span>
          <span style="text-align:right;font-weight:600;color:${primaryColor};">${pctCol}</span>
        </div>
        <div style="width:100%;height:7px;border-radius:9999px;background-color:${trackColor};overflow:hidden;">
          <div style="width:${pct}%;height:100%;border-radius:9999px;background-color:${primaryColor};transition:width 0.25s ease;"></div>
        </div>
      `;
    });
  };

  // =========================================================================
  // 4. SIDEBAR BATCH COMPARISON (2025-26 vs 2026-27)
  // =========================================================================
  const buildComparisonPairs = (store) => {
    const subjectsMap = { ...(store.subjects || {}) };

    const allIds = new Set([
      ...Object.keys(subjectsMap),
      ...Object.values(store.lectures || {}).map((l) => l.subjectId),
      ...Object.values(store.chapterTotals || {}).map((c) => c.subjectId)
    ]);

    allIds.forEach((sid) => {
      if (!sid || sid === 'default-subject') return;
      if (!subjectsMap[sid]) {
        const sampleLec = Object.values(store.lectures || {}).find((l) => l.subjectId === sid);
        let inferredTitle = sid;
        if (sampleLec?.recordingsUrl) {
          try {
            const u = new URL(sampleLec.recordingsUrl);
            inferredTitle = u.searchParams.get('subject') || sid;
          } catch (_) {}
        }
        const meta = parseSubjectMeta(inferredTitle);
        subjectsMap[sid] = {
          subjectId: sid,
          title: meta.title,
          baseTitle: meta.baseTitle,
          baseKey: meta.baseKey,
          batchYear: meta.batchYear,
          category: null,
          url: null
        };
      }
    });

    const chapterStatsBySubject = new Map();
    const ensureChap = (sid, chKey, chName) => {
      if (!chapterStatsBySubject.has(sid)) chapterStatsBySubject.set(sid, new Map());
      const m = chapterStatsBySubject.get(sid);
      if (!m.has(chKey)) {
        m.set(chKey, {
          chapterKey: chKey,
          chapterName: chName || chKey,
          lecCount: 0,
          totalSec: 0,
          timedCount: 0
        });
      }
      return m.get(chKey);
    };

    Object.values(store.chapterTotals || {}).forEach((ct) => {
      if (!ct?.subjectId || !ct?.chapterKey) return;
      const entry = ensureChap(ct.subjectId, ct.chapterKey, ct.chapterName);
      entry.lecCount = Math.max(entry.lecCount, Number(ct.domCount) || 0);
      if (ct.chapterName) entry.chapterName = ct.chapterName;
    });

    const seenCounts = new Map();
    Object.values(store.lectures || {}).forEach((lec) => {
      if (!lec?.subjectId || !lec?.chapterKey) return;
      const entry = ensureChap(lec.subjectId, lec.chapterKey, lec.chapterName);
      if (lec.chapterName) entry.chapterName = lec.chapterName;

      const sk = `${lec.subjectId}::${lec.chapterKey}`;
      seenCounts.set(sk, (seenCounts.get(sk) || 0) + 1);
      entry.lecCount = Math.max(entry.lecCount, seenCounts.get(sk));

      if (typeof lec.seconds === 'number' && lec.seconds > 0) {
        entry.totalSec += lec.seconds;
        entry.timedCount += 1;
      }
    });

    const groups = new Map();
    // Process subjects with an explicit batchYear ('25-26' or '26-27') first so
    // an untagged subject never occupies currSub and gets overwritten later.
    const sortedSubjects = Object.values(subjectsMap).sort((a, b) => {
      const aHasYear = (a.batchYear === '25-26' || a.batchYear === '26-27') ? 0 : 1;
      const bHasYear = (b.batchYear === '25-26' || b.batchYear === '26-27') ? 0 : 1;
      return aHasYear - bHasYear;
    });

    sortedSubjects.forEach((sub) => {
      if (!chapterStatsBySubject.has(sub.subjectId) && !sub.batchYear) return;
      // Re-derive baseTitle/baseKey dynamically from sub.title so cached stores
      // with old stripped keys (e.g. Crash Course) separate immediately.
      const freshMeta = parseSubjectMeta(sub.title);
      const key = freshMeta.baseKey || sub.baseKey || normalizeKey(sub.title);
      const displayBaseTitle = freshMeta.baseTitle || sub.baseTitle || sub.title;
      if (!groups.has(key)) {
        groups.set(key, {
          baseKey: key,
          baseTitle: displayBaseTitle,
          category: sub.category || null,
          oldSub: null,
          currSub: null
        });
      }
      const g = groups.get(key);
      if (sub.category && !g.category) g.category = sub.category;
      const chapCount = chapterStatsBySubject.get(sub.subjectId)?.size || 0;
      if (sub.batchYear === '25-26') {
        const prevCount = g.oldSub ? (chapterStatsBySubject.get(g.oldSub.subjectId)?.size || 0) : -1;
        if (!g.oldSub || chapCount > prevCount) {
          g.oldSub = sub;
        }
      } else if (sub.batchYear === '26-27') {
        const prevCount = g.currSub ? (chapterStatsBySubject.get(g.currSub.subjectId)?.size || 0) : -1;
        if (!g.currSub || chapCount > prevCount) {
          g.currSub = sub;
        }
      } else if (!g.currSub) {
        g.currSub = sub;
      } else if (!g.oldSub && g.currSub.subjectId !== sub.subjectId) {
        g.oldSub = sub;
      }
    });

    const pairs = [];
    groups.forEach((g) => {
      const oldMap = g.oldSub ? (chapterStatsBySubject.get(g.oldSub.subjectId) || new Map()) : new Map();
      const currMap = g.currSub ? (chapterStatsBySubject.get(g.currSub.subjectId) || new Map()) : new Map();
      if (oldMap.size === 0 && currMap.size === 0) return;

      const commonKeys = [];
      const currOnlyKeys = [];
      const oldOnlyKeys = [];

      currMap.forEach((_, k) => {
        if (oldMap.has(k)) commonKeys.push(k);
        else currOnlyKeys.push(k);
      });
      oldMap.forEach((_, k) => {
        if (!currMap.has(k)) oldOnlyKeys.push(k);
      });

      const orderedKeys = [...commonKeys, ...currOnlyKeys, ...oldOnlyKeys];
      const rows = orderedKeys.map((k) => {
        const o = oldMap.get(k) || null;
        const c = currMap.get(k) || null;
        return {
          chapterKey: k,
          chapterName: (c?.chapterName || o?.chapterName || k),
          isCommon: Boolean(o && c),
          old: o,
          curr: c
        };
      });

      pairs.push({
        ...g,
        commonCount: commonKeys.length,
        rows
      });
    });

    return pairs;
  };

  // Search a chapter name across every tracked subject/teacher (25-26 and 26-27)
  // and return a flat, comparison-ready list of matching entries.
  const buildChapterSearchMatches = (store, rawQuery) => {
    const q = normalizeKey(rawQuery);
    if (!q) return [];

    const subjectsMap = { ...(store.subjects || {}) };
    const allIds = new Set([
      ...Object.keys(subjectsMap),
      ...Object.values(store.lectures || {}).map((l) => l.subjectId),
      ...Object.values(store.chapterTotals || {}).map((c) => c.subjectId)
    ]);

    allIds.forEach((sid) => {
      if (!sid || sid === 'default-subject') return;
      if (!subjectsMap[sid]) {
        const sampleLec = Object.values(store.lectures || {}).find((l) => l.subjectId === sid);
        let inferredTitle = sid;
        if (sampleLec?.recordingsUrl) {
          try {
            const u = new URL(sampleLec.recordingsUrl);
            inferredTitle = u.searchParams.get('subject') || sid;
          } catch (_) {}
        }
        const meta = parseSubjectMeta(inferredTitle);
        subjectsMap[sid] = {
          subjectId: sid,
          title: meta.title,
          baseTitle: meta.baseTitle,
          baseKey: meta.baseKey,
          batchYear: meta.batchYear,
          category: null,
          url: null
        };
      }
    });

    const statsBySubjectChapter = new Map();
    const ensureEntry = (sid, chKey, chName) => {
      const k = `${sid}::${chKey}`;
      if (!statsBySubjectChapter.has(k)) {
        statsBySubjectChapter.set(k, {
          subjectId: sid,
          chapterKey: chKey,
          chapterName: chName || chKey,
          lecCount: 0,
          totalSec: 0,
          timedCount: 0
        });
      }
      return statsBySubjectChapter.get(k);
    };

    Object.values(store.chapterTotals || {}).forEach((ct) => {
      if (!ct?.subjectId || !ct?.chapterKey) return;
      const entry = ensureEntry(ct.subjectId, ct.chapterKey, ct.chapterName);
      entry.lecCount = Math.max(entry.lecCount, Number(ct.domCount) || 0);
      if (ct.chapterName) entry.chapterName = ct.chapterName;
    });

    const seenCounts = new Map();
    Object.values(store.lectures || {}).forEach((lec) => {
      if (!lec?.subjectId || !lec?.chapterKey) return;
      const entry = ensureEntry(lec.subjectId, lec.chapterKey, lec.chapterName);
      if (lec.chapterName) entry.chapterName = lec.chapterName;

      const sk = `${lec.subjectId}::${lec.chapterKey}`;
      seenCounts.set(sk, (seenCounts.get(sk) || 0) + 1);
      entry.lecCount = Math.max(entry.lecCount, seenCounts.get(sk));

      if (typeof lec.seconds === 'number' && lec.seconds > 0) {
        entry.totalSec += lec.seconds;
        entry.timedCount += 1;
      }
    });

    const tokens = q.split(/\s+/).filter(Boolean);
    const matches = [];

    statsBySubjectChapter.forEach((item) => {
      const chapNorm = normalizeKey(item.chapterName);
      const matchesAllTokens = tokens.every((tok) => chapNorm.includes(tok));
      if (!matchesAllTokens) return;

      const sub = subjectsMap[item.subjectId] || {
        subjectId: item.subjectId,
        title: item.subjectId,
        baseTitle: item.subjectId,
        batchYear: null
      };

      const isExact = chapNorm === q;
      const isPrefix = chapNorm.startsWith(q);
      const rank = isExact ? 0 : (isPrefix ? 1 : 2);

      matches.push({
        ...item,
        subjectTitle: sub.title || sub.baseTitle || item.subjectId,
        baseTitle: sub.baseTitle || sub.title || item.subjectId,
        batchYear: sub.batchYear || 'Batch',
        rank
      });
    });

    matches.sort((a, b) => {
      if (a.rank !== b.rank) return a.rank - b.rank;
      const byChap = a.chapterName.localeCompare(b.chapterName);
      if (byChap !== 0) return byChap;
      const bySub = a.subjectTitle.localeCompare(b.subjectTitle);
      if (bySub !== 0) return bySub;
      return String(a.batchYear).localeCompare(String(b.batchYear));
    });

    return matches;
  };

  const renderChapterSearchResultsHtml = (store, pal) => {
    const trimmed = chapterSearchQuery.trim();
    if (!trimmed) return '';

    const matches = buildChapterSearchMatches(store, trimmed);
    const formatSearchMetric = (item) => {
      const lecStr = `${item.lecCount} lec`;
      const durStr = item.totalSec > 0
        ? (item.timedCount < item.lecCount
            ? `${formatCompactDuration(item.totalSec)} <span style="font-size:11px;color:${pal.textMuted};font-weight:400;">(${item.timedCount}/${item.lecCount})</span>`
            : formatCompactDuration(item.totalSec))
        : (item.lecCount > 0 ? `<span style="color:${pal.textMuted};font-weight:400;">0/${item.lecCount} timed</span>` : '0m');

      return `
        <div style="display:inline-flex;align-items:baseline;justify-content:flex-end;gap:8px;font-variant-numeric:tabular-nums;">
          <span style="font-size:12.5px;color:${pal.textSecondary};font-weight:500;">${lecStr}</span>
          <span style="color:${pal.border};">|</span>
          <span style="font-size:13.5px;font-weight:700;color:${pal.accent};min-width:54px;text-align:right;">${durStr}</span>
        </div>
      `;
    };

    if (matches.length === 0) {
      return `
        <div style="border:1px solid ${pal.border};border-radius:12px;background:${pal.cardBg};padding:18px 20px;color:${pal.textMuted};font-size:13px;">
          No tracked chapter matching "<strong style="color:${pal.textPrimary};">${escapeHtml(trimmed)}</strong>" found across any subject yet.
        </div>
      `;
    }

    const totalSearchSec = matches.reduce((acc, m) => acc + (m.totalSec || 0), 0);
    const totalSearchLec = matches.reduce((acc, m) => acc + (m.lecCount || 0), 0);

    const rowsHtml = matches.map((m, idx) => {
      const is26 = m.batchYear === '26-27';
      const batchBadge = `
        <span style="display:inline-flex;align-items:center;padding:2px 8px;border-radius:9999px;font-size:11px;font-weight:700;background:${is26 ? toRgba(pal.accent, 0.14) : pal.pillBg};color:${is26 ? pal.accent : pal.textSecondary};border:1px solid ${is26 ? toRgba(pal.accent, 0.3) : pal.pillBorder};">
          ${escapeHtml(m.batchYear)}
        </span>
      `;

      return `
        <tr class="pkm-m-comp-row" style="border-top:1px solid ${pal.rowBorder};background:${pal.rowCommonBg};transition:background-color 0.15s ease;">
          <td style="padding:11px 14px;color:${pal.textMuted};font-size:12px;font-variant-numeric:tabular-nums;width:44px;text-align:center;">${idx + 1}</td>
          <td style="padding:11px 14px;font-weight:600;color:${pal.textPrimary};font-size:13.5px;">${escapeHtml(m.chapterName)}</td>
          <td style="padding:11px 14px;color:${pal.textSecondary};font-size:13px;font-weight:500;">${escapeHtml(m.subjectTitle)}</td>
          <td style="padding:11px 12px;text-align:center;white-space:nowrap;">${batchBadge}</td>
          <td style="padding:11px 16px;text-align:right;white-space:nowrap;">${formatSearchMetric(m)}</td>
        </tr>
      `;
    }).join('');

    return `
      <div id="pkm-m-chapter-search-card" style="border:1px solid ${toRgba(pal.accent, 0.35)};border-radius:12px;background:${pal.cardBg};overflow:hidden;box-shadow:0 1px 3px rgba(0,0,0,${pal.dark ? '0.25' : '0.04'});">
        <div style="display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:12px;padding:14px 18px;background:${toRgba(pal.accent, pal.dark ? 0.1 : 0.05)};border-bottom:1px solid ${pal.border};">
          <div>
            <div style="font-size:15px;font-weight:700;color:${pal.textPrimary};">Chapter Search: "${escapeHtml(trimmed)}"</div>
            <div style="font-size:12px;color:${pal.textMuted};margin-top:2px;">
              Found in ${matches.length} subject/batch entry${matches.length === 1 ? '' : ' entries'} across all teachers
            </div>
          </div>
          <div style="display:inline-flex;align-items:center;gap:8px;padding:4px 10px;border-radius:9999px;background:${pal.pillBg};border:1px solid ${pal.pillBorder};font-size:12px;font-weight:600;color:${pal.textSecondary};font-variant-numeric:tabular-nums;">
            <span>${totalSearchLec} total lec</span>
            <span style="color:${pal.border};">·</span>
            <span style="color:${pal.accent};">${formatCompactDuration(totalSearchSec)} combined</span>
          </div>
        </div>
        <div style="overflow-x:auto;">
          <table style="width:100%;border-collapse:collapse;font-size:13px;text-align:left;">
            <thead>
              <tr style="background:${pal.headerBg};color:${pal.textSecondary};border-bottom:1px solid ${pal.border};">
                <th style="padding:10px 14px;width:44px;text-align:center;font-size:11px;font-weight:700;letter-spacing:0.04em;text-transform:uppercase;">#</th>
                <th style="padding:10px 14px;font-size:11px;font-weight:700;letter-spacing:0.04em;text-transform:uppercase;">Matched Chapter</th>
                <th style="padding:10px 14px;font-size:11px;font-weight:700;letter-spacing:0.04em;text-transform:uppercase;">Teacher / Subject</th>
                <th style="padding:10px 12px;text-align:center;font-size:11px;font-weight:700;letter-spacing:0.04em;text-transform:uppercase;">Batch</th>
                <th style="padding:10px 16px;text-align:right;font-size:11px;font-weight:700;letter-spacing:0.04em;text-transform:uppercase;">Lectures &amp; Total Length</th>
              </tr>
            </thead>
            <tbody>
              ${rowsHtml}
            </tbody>
          </table>
        </div>
      </div>
    `;
  };

  const renderComparisonView = (force = false) => {
    if (!isDomInjectionAllowed()) return;
    const mainEl = document.querySelector('main');
    if (!mainEl) return;

    const existingView = [...mainEl.children].find((el) => el.dataset?.pkmMetricsCompView === '1');

    // Never clobber the active search input while the user is typing into it
    if (!force && existingView && document.activeElement?.id === 'pkm-m-chapter-search-input') {
      return;
    }

    mainEl.dataset.pkmMetricsComparisonOpen = '1';
    const store = loadStore();
    const primary = getPrimaryColor();
    const pal = getComparisonPalette(primary);
    const pairs = buildComparisonPairs(store);

    if (pairs.length > 0 && !hasInitializedDefaultAccordion) {
      openAccordions.add(pairs[0].baseKey);
      hasInitializedDefaultAccordion = true;
    }

    [...mainEl.children].forEach((child) => {
      if (child.dataset?.pkmMetricsCompView !== '1') {
        if (child.style.display !== 'none') {
          child.dataset.pkmMetricsPrevDisplay = child.style.display || '';
        }
        child.style.display = 'none';
      }
    });

    let view = existingView;
    if (!view) {
      view = document.createElement('div');
      view.className = 'pkm-m-comp-host';
      view.dataset.pkmUi = '1';
      view.dataset.pkmMetrics = '1';
      view.dataset.pkmMetricsCompView = '1';
      view.style.cssText = 'display:flex;flex-direction:column;gap:16px;width:100%;';
      mainEl.appendChild(view);
    }
    view.style.display = 'flex';

    const formatCell = (stat) => {
      if (!stat) {
        return `<span style="color:${pal.textMuted};font-weight:400;">—</span>`;
      }
      const lecStr = `${stat.lecCount} lec`;
      const durStr = stat.totalSec > 0
        ? (stat.timedCount < stat.lecCount
            ? `${formatCompactDuration(stat.totalSec)} <span style="font-size:11px;color:${pal.textMuted};font-weight:400;">(${stat.timedCount}/${stat.lecCount})</span>`
            : formatCompactDuration(stat.totalSec))
        : (stat.lecCount > 0 ? `<span style="color:${pal.textMuted};font-weight:400;">0/${stat.lecCount} timed</span>` : '0m');
      return `
        <div style="display:inline-flex;align-items:baseline;justify-content:flex-end;gap:8px;">
          <span style="font-size:12.5px;color:${pal.textSecondary};font-weight:500;">${lecStr}</span>
          <span style="color:${pal.border};">|</span>
          <span style="font-size:13px;font-weight:700;color:${pal.accent};min-width:52px;text-align:right;">${durStr}</span>
        </div>
      `;
    };

    const formatDeltaCell = (oldStat, currStat) => {
      if (!oldStat || !currStat) {
        return `<span style="color:${pal.textMuted};font-size:12px;">—</span>`;
      }
      const dLec = currStat.lecCount - oldStat.lecCount;
      const dSec = currStat.totalSec - oldStat.totalSec;
      const lecPart = dLec === 0 ? '0 lec' : `${dLec > 0 ? '+' : ''}${dLec} lec`;
      const durPart = (oldStat.totalSec > 0 || currStat.totalSec > 0) ? formatSignedDurationDelta(dSec) : '0m';
      const isShorter = dSec < 0 || (dSec === 0 && dLec < 0);
      const isLonger = dSec > 0 || (dSec === 0 && dLec > 0);
      const bg = isShorter ? pal.deltaShortBg : isLonger ? pal.deltaLongBg : pal.deltaNeutralBg;
      const fg = isShorter ? pal.deltaShortFg : isLonger ? pal.deltaLongFg : pal.deltaNeutralFg;
      const border = isShorter ? pal.deltaShortBorder : isLonger ? pal.deltaLongBorder : pal.deltaNeutralBorder;

      return `
        <span style="display:inline-flex;align-items:center;gap:6px;padding:3px 9px;border-radius:9999px;font-size:12px;font-weight:600;font-variant-numeric:tabular-nums;background:${bg};color:${fg};border:1px solid ${border};">
          <span>${lecPart}</span>
          <span style="opacity:0.45;">·</span>
          <span>${durPart}</span>
        </span>
      `;
    };

    const cardsHtml = pairs.length === 0
      ? `
        <div style="padding:28px;border-radius:12px;border:1px solid ${pal.border};background:${pal.cardBg};color:${pal.textSecondary};font-size:13.5px;line-height:1.6;">
          No course comparison data recorded yet. Visit any <strong style="color:${pal.textPrimary};">25-26</strong> and <strong style="color:${pal.textPrimary};">26-27</strong> subject pages to populate chapter counts and lecture durations.
        </div>
      `
      : pairs.map((pair) => {
          const isOpen = openAccordions.has(pair.baseKey);
          const oldLabel = pair.oldSub?.title || `${pair.baseTitle} (25-26)`;
          const currLabel = pair.currSub?.title || `${pair.baseTitle} (26-27)`;

          let sumOldLec = 0;
          let sumOldSec = 0;
          let sumCurrLec = 0;
          let sumCurrSec = 0;
          let commonOldLec = 0;
          let commonOldSec = 0;
          let commonCurrLec = 0;
          let commonCurrSec = 0;

          pair.rows.forEach((r) => {
            if (r.old) {
              sumOldLec += r.old.lecCount;
              sumOldSec += r.old.totalSec;
            }
            if (r.curr) {
              sumCurrLec += r.curr.lecCount;
              sumCurrSec += r.curr.totalSec;
            }
            if (r.isCommon) {
              commonOldLec += r.old.lecCount;
              commonOldSec += r.old.totalSec;
              commonCurrLec += r.curr.lecCount;
              commonCurrSec += r.curr.totalSec;
            }
          });

          const rowsHtml = pair.rows.map((r, idx) => {
            const statusDot = r.isCommon
              ? `<span title="Present in both batches" style="display:inline-block;width:7px;height:7px;border-radius:9999px;background:${pal.accent};flex-shrink:0;"></span>`
              : `<span title="${r.curr ? '26-27 Only' : '25-26 Only'}" style="display:inline-flex;align-items:center;padding:1px 6px;border-radius:4px;font-size:10.5px;font-weight:600;background:${pal.pillBg};color:${pal.textMuted};border:1px solid ${pal.pillBorder};flex-shrink:0;">${r.curr ? '26-27' : '25-26'}</span>`;

            return `
              <tr class="pkm-m-comp-row" style="border-top:1px solid ${pal.rowBorder};background:${r.isCommon ? pal.rowCommonBg : pal.rowAltBg};transition:background-color 0.15s ease;">
                <td style="padding:11px 14px;color:${pal.textMuted};font-size:12px;font-variant-numeric:tabular-nums;width:44px;text-align:center;">${idx + 1}</td>
                <td style="padding:11px 14px;font-weight:600;color:${pal.textPrimary};font-size:13.5px;">
                  <div style="display:flex;align-items:center;gap:9px;">
                    ${statusDot}
                    <span>${escapeHtml(r.chapterName)}</span>
                  </div>
                </td>
                <td style="padding:11px 16px;white-space:nowrap;font-variant-numeric:tabular-nums;text-align:right;">${formatCell(r.old)}</td>
                <td style="padding:11px 16px;white-space:nowrap;font-variant-numeric:tabular-nums;text-align:right;">${formatCell(r.curr)}</td>
                <td style="padding:11px 16px;white-space:nowrap;font-variant-numeric:tabular-nums;text-align:right;">${formatDeltaCell(r.old, r.curr)}</td>
              </tr>
            `;
          }).join('');

          return `
            <div class="pkm-m-comp-card" data-base-key="${escapeHtml(pair.baseKey)}" style="border:1px solid ${pal.border};border-radius:12px;background:${pal.cardBg};overflow:hidden;box-shadow:0 1px 3px rgba(0,0,0,${pal.dark ? '0.25' : '0.03'});">
              <button type="button" class="pkm-m-comp-toggle" data-base-key="${escapeHtml(pair.baseKey)}" style="width:100%;display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:14px;padding:15px 18px;background:${isOpen ? pal.subtleBg : pal.cardBg};border:none;cursor:pointer;text-align:left;transition:background-color 0.15s ease;">
                <div style="display:flex;align-items:center;gap:12px;min-width:0;">
                  <span style="display:inline-flex;align-items:center;justify-content:center;width:24px;height:24px;border-radius:7px;background:${toRgba(pal.accent, 0.14)};color:${pal.accent};font-weight:700;font-size:12px;flex-shrink:0;">
                    ${isOpen ? '▾' : '▸'}
                  </span>
                  <div style="min-width:0;">
                    <div style="font-size:15.5px;font-weight:700;color:${pal.textPrimary};letter-spacing:-0.01em;">${escapeHtml(pair.baseTitle)}</div>
                    <div style="font-size:12px;color:${pal.textMuted};margin-top:2px;">
                      ${pair.commonCount} common chapter${pair.commonCount === 1 ? '' : 's'} · ${pair.rows.length} total tracked
                    </div>
                  </div>
                </div>
                <div style="display:flex;flex-wrap:wrap;align-items:center;gap:8px;font-size:12px;font-variant-numeric:tabular-nums;">
                  <span style="padding:4px 10px;border-radius:9999px;background:${pal.pillBg};color:${pal.textSecondary};border:1px solid ${pal.pillBorder};font-weight:600;">
                    25–26: ${sumOldLec} lec · ${formatCompactDuration(sumOldSec)}
                  </span>
                  <span style="padding:4px 10px;border-radius:9999px;background:${toRgba(pal.accent, 0.14)};color:${pal.accent};border:1px solid ${toRgba(pal.accent, 0.3)};font-weight:600;">
                    26–27: ${sumCurrLec} lec · ${formatCompactDuration(sumCurrSec)}
                  </span>
                </div>
              </button>

              <div style="display:${isOpen ? 'block' : 'none'};overflow-x:auto;border-top:1px solid ${pal.border};">
                <table style="width:100%;border-collapse:collapse;font-size:13px;text-align:left;">
                  <thead>
                    <tr style="background:${pal.headerBg};color:${pal.textSecondary};border-bottom:1px solid ${pal.border};">
                      <th style="padding:11px 14px;width:44px;text-align:center;font-size:11px;font-weight:700;letter-spacing:0.04em;text-transform:uppercase;">#</th>
                      <th style="padding:11px 14px;font-size:11px;font-weight:700;letter-spacing:0.04em;text-transform:uppercase;">
                        <div>Chapter</div>
                        <div style="font-size:11px;font-weight:400;text-transform:none;letter-spacing:0;color:${pal.textMuted};margin-top:2px;">Common chapters pinned first</div>
                      </th>
                      <th style="padding:11px 16px;text-align:right;font-size:11px;font-weight:700;letter-spacing:0.04em;text-transform:uppercase;">
                        <div>2025–26 Batch</div>
                        <div style="font-size:11px;font-weight:400;text-transform:none;letter-spacing:0;color:${pal.textMuted};margin-top:2px;">${escapeHtml(oldLabel)}</div>
                      </th>
                      <th style="padding:11px 16px;text-align:right;font-size:11px;font-weight:700;letter-spacing:0.04em;text-transform:uppercase;">
                        <div>2026–27 Batch</div>
                        <div style="font-size:11px;font-weight:400;text-transform:none;letter-spacing:0;color:${pal.accent};margin-top:2px;">${escapeHtml(currLabel)}</div>
                      </th>
                      <th style="padding:11px 16px;text-align:right;font-size:11px;font-weight:700;letter-spacing:0.04em;text-transform:uppercase;">
                        <div>Difference</div>
                        <div style="font-size:11px;font-weight:400;text-transform:none;letter-spacing:0;color:${pal.textMuted};margin-top:2px;">26–27 vs 25–26</div>
                      </th>
                    </tr>
                  </thead>
                  <tbody>
                    ${rowsHtml}
                  </tbody>
                  <tfoot>
                    ${pair.commonCount > 0 ? `
                    <tr style="border-top:2px solid ${pal.border};background:${toRgba(pal.accent, pal.dark ? 0.1 : 0.05)};font-weight:600;font-variant-numeric:tabular-nums;">
                      <td style="padding:11px 14px;"></td>
                      <td style="padding:11px 14px;color:${pal.accent};font-size:13px;">Common Chapters Subtotal (${pair.commonCount})</td>
                      <td style="padding:11px 16px;text-align:right;">${formatCell({ lecCount: commonOldLec, totalSec: commonOldSec, timedCount: commonOldLec })}</td>
                      <td style="padding:11px 16px;text-align:right;">${formatCell({ lecCount: commonCurrLec, totalSec: commonCurrSec, timedCount: commonCurrLec })}</td>
                      <td style="padding:11px 16px;text-align:right;">${formatDeltaCell({ lecCount: commonOldLec, totalSec: commonOldSec }, { lecCount: commonCurrLec, totalSec: commonCurrSec })}</td>
                    </tr>` : ''}
                    <tr style="border-top:1px solid ${pal.border};background:${pal.headerBg};font-weight:700;font-variant-numeric:tabular-nums;">
                      <td style="padding:12px 14px;"></td>
                      <td style="padding:12px 14px;color:${pal.textPrimary};font-size:13.5px;">All Tracked Chapters Total</td>
                      <td style="padding:12px 16px;text-align:right;">${formatCell({ lecCount: sumOldLec, totalSec: sumOldSec, timedCount: sumOldLec })}</td>
                      <td style="padding:12px 16px;text-align:right;">${formatCell({ lecCount: sumCurrLec, totalSec: sumCurrSec, timedCount: sumCurrLec })}</td>
                      <td style="padding:12px 16px;text-align:right;">${formatDeltaCell({ lecCount: sumOldLec, totalSec: sumOldSec }, { lecCount: sumCurrLec, totalSec: sumCurrSec })}</td>
                    </tr>
                  </tfoot>
                </table>
              </div>
            </div>
          `;
        }).join('');

    view.innerHTML = `
      <style>
        .pkm-m-comp-wrap {
          display: flex;
          flex-direction: column;
          gap: 16px;
          width: 100%;
          font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
        }
        .pkm-m-comp-row:hover {
          background-color: ${pal.rowHoverBg} !important;
        }
        .pkm-m-comp-toggle:hover {
          background-color: ${pal.toggleHoverBg} !important;
        }
        #pkm-m-chapter-search-input::placeholder {
          color: ${pal.textMuted};
        }
      </style>
      <div class="pkm-m-comp-wrap">
      <div style="display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:12px;padding-bottom:4px;width:100%;">
        <div>
          <h1 style="margin:0;font-size:21px;font-weight:700;color:${pal.textPrimary};letter-spacing:-0.01em;">Batch Comparison (2025–26 vs 2026–27)</h1>
          <div style="font-size:13px;color:${pal.textMuted};margin-top:3px;display:flex;flex-wrap:wrap;align-items:center;gap:10px;">
            <span>Side-by-side lecture count &amp; duration comparison</span>
            <span style="color:${pal.border};">•</span>
            <span style="display:inline-flex;align-items:center;gap:5px;"><span style="display:inline-block;width:7px;height:7px;border-radius:9999px;background:${pal.accent};"></span> Common chapter</span>
          </div>
        </div>
        <div style="display:flex;flex-wrap:wrap;gap:8px;">
          ${pairs.length > 0 ? `
            <button type="button" id="pkm-m-comp-expand-all" style="padding:6px 12px;border-radius:7px;border:1px solid ${pal.border};background:${pal.cardBg};color:${pal.textSecondary};font-size:12px;font-weight:600;cursor:pointer;">Expand All</button>
            <button type="button" id="pkm-m-comp-collapse-all" style="padding:6px 12px;border-radius:7px;border:1px solid ${pal.border};background:${pal.cardBg};color:${pal.textSecondary};font-size:12px;font-weight:600;cursor:pointer;">Collapse All</button>
          ` : ''}
          <button type="button" id="pkm-m-comp-close" style="padding:6px 12px;border-radius:7px;border:1px solid ${toRgba(pal.accent, 0.35)};background:${toRgba(pal.accent, 0.14)};color:${pal.accent};font-size:12px;font-weight:600;cursor:pointer;">Back to Portal</button>
        </div>
      </div>

      <div style="display:flex;align-items:center;gap:10px;padding:10px 14px;border-radius:10px;border:1px solid ${pal.border};background:${pal.inputBg};width:100%;box-sizing:border-box;">
        <svg viewBox="64 64 896 896" width="15" height="15" fill="${pal.textMuted}" aria-hidden="true" style="flex-shrink:0;">
          <path d="M909.6 854.5L649.9 594.8C690.2 542.7 712 479 712 412c0-80.2-31.3-155.4-87.9-212.1-56.6-56.7-132-87.9-212.1-87.9s-155.5 31.3-212.1 87.9C143.2 256.5 112 331.8 112 412c0 80.1 31.3 155.5 87.9 212.1C256.5 680.8 331.8 712 412 712c67 0 130.6-21.8 182.7-62l259.7 259.6a8.2 8.2 0 0011.6 0l43.6-43.5a8.2 8.2 0 000-11.6zM570.4 570.4C528 612.7 471.8 636 412 636s-116-23.3-158.4-65.6C211.3 528 188 471.8 188 412s23.3-116.1 65.6-158.4C296 211.3 352.2 188 412 188s116.1 23.2 158.4 65.6S636 352.2 636 412s-23.3 116.1-65.6 158.4z"></path>
        </svg>
        <input
          type="text"
          id="pkm-m-chapter-search-input"
          value="${escapeHtml(chapterSearchDraft)}"
          placeholder="Search any chapter across all teachers & batches (e.g., Conic Sections) and press Enter..."
          style="flex:1;width:100%;min-width:240px;border:none;outline:none;font-size:13.5px;color:${pal.textPrimary};background:transparent;"
        />
        <button type="button" id="pkm-m-chapter-search-submit" style="padding:6px 14px;border-radius:7px;border:1px solid ${primary};background:${primary};color:#fff;font-size:12.5px;font-weight:600;cursor:pointer;flex-shrink:0;">Search</button>
        <button type="button" id="pkm-m-chapter-search-clear" style="display:${(chapterSearchDraft || chapterSearchQuery) ? 'inline-block' : 'none'};padding:6px 11px;border-radius:7px;border:1px solid ${pal.border};background:${pal.pillBg};color:${pal.textSecondary};font-size:12.5px;font-weight:600;cursor:pointer;flex-shrink:0;">Clear</button>
      </div>

      <div id="pkm-m-search-results-container" style="width:100%;">
        ${renderChapterSearchResultsHtml(store, pal)}
      </div>

      <div style="display:flex;flex-direction:column;gap:14px;width:100%;">
        ${cardsHtml}
      </div>
      </div>
    `;

    const executeChapterSearch = () => {
      const inputEl = view.querySelector('#pkm-m-chapter-search-input');
      chapterSearchDraft = inputEl ? inputEl.value : chapterSearchDraft;
      chapterSearchQuery = chapterSearchDraft.trim();
      renderComparisonView(true);
      const refocused = view.querySelector('#pkm-m-chapter-search-input');
      if (refocused) {
        refocused.focus();
        refocused.setSelectionRange(refocused.value.length, refocused.value.length);
      }
    };

    const searchInput = view.querySelector('#pkm-m-chapter-search-input');
    if (searchInput) {
      searchInput.oninput = (e) => {
        chapterSearchDraft = e.target.value || '';
        const clearBtn = view.querySelector('#pkm-m-chapter-search-clear');
        if (clearBtn) {
          clearBtn.style.display = (chapterSearchDraft || chapterSearchQuery) ? 'inline-block' : 'none';
        }
      };
      searchInput.onkeydown = (e) => {
        if (e.key === 'Enter') {
          e.preventDefault();
          executeChapterSearch();
        }
      };
    }

    const submitSearchBtn = view.querySelector('#pkm-m-chapter-search-submit');
    if (submitSearchBtn) {
      submitSearchBtn.onclick = () => executeChapterSearch();
    }

    const clearSearchBtn = view.querySelector('#pkm-m-chapter-search-clear');
    if (clearSearchBtn) {
      clearSearchBtn.onclick = () => {
        chapterSearchDraft = '';
        chapterSearchQuery = '';
        renderComparisonView(true);
        setTimeout(() => view.querySelector('#pkm-m-chapter-search-input')?.focus(), 0);
      };
    }

    view.querySelectorAll('.pkm-m-comp-toggle').forEach((btn) => {
      btn.onclick = () => {
        const k = btn.getAttribute('data-base-key');
        if (openAccordions.has(k)) openAccordions.delete(k);
        else openAccordions.add(k);
        renderComparisonView();
      };
    });

    const expAll = view.querySelector('#pkm-m-comp-expand-all');
    if (expAll) {
      expAll.onclick = () => {
        pairs.forEach((p) => openAccordions.add(p.baseKey));
        renderComparisonView();
      };
    }

    const colAll = view.querySelector('#pkm-m-comp-collapse-all');
    if (colAll) {
      colAll.onclick = () => {
        openAccordions.clear();
        renderComparisonView();
      };
    }

    const closeBtn = view.querySelector('#pkm-m-comp-close');
    if (closeBtn) {
      closeBtn.onclick = () => closeComparisonView();
    }
  };

  const closeComparisonView = () => {
    if (!comparisonViewOpen) return;
    comparisonViewOpen = false;
    const mainEl = document.querySelector('main');
    if (mainEl) {
      delete mainEl.dataset.pkmMetricsComparisonOpen;
      [...mainEl.children].forEach((child) => {
        if (child.dataset?.pkmMetricsCompView === '1') {
          child.style.display = 'none';
        } else {
          child.style.display = child.dataset.pkmMetricsPrevDisplay || '';
        }
      });
    }

    const navItem = document.getElementById('pkm-m-sidebar-compare-item');
    if (navItem) {
      navItem.classList.remove('ant-menu-item-selected');
    }
    run();
  };

  const openComparisonView = () => {
    comparisonViewOpen = true;
    const navItem = document.getElementById('pkm-m-sidebar-compare-item');
    if (navItem) {
      navItem.classList.add('ant-menu-item-selected');
    }
    renderComparisonView();
  };

  const ensureSidebarComparisonItem = () => {
    if (!isDomInjectionAllowed()) return;
    const sidebarMenu = document.querySelector('aside .ant-menu, .ant-layout-sider .ant-menu');
    if (!sidebarMenu) return;

    if (!sidebarMenu.dataset.pkmMetricsBound) {
      sidebarMenu.dataset.pkmMetricsBound = '1';
      sidebarMenu.addEventListener('click', (e) => {
        const clickedItem = e.target.closest('.ant-menu-item');
        if (clickedItem && !clickedItem.closest('[data-pkm-ui]') && comparisonViewOpen) {
          closeComparisonView();
        }
      });
    }

    let item = document.getElementById('pkm-m-sidebar-compare-item');
    if (!item) {
      const siblingItem = [...sidebarMenu.querySelectorAll('.ant-menu-item')].find(
        (el) => !el.closest('[data-pkm-ui]')
      );

      if (siblingItem) {
        item = siblingItem.cloneNode(true);
        item.id = 'pkm-m-sidebar-compare-item';
        item.dataset.pkmUi = '1';
        item.dataset.pkmMetrics = '1';
        item.classList.remove('ant-menu-item-selected', 'ant-menu-item-active');
        item.removeAttribute('aria-current');

        const iconSlot = item.querySelector('.ant-menu-item-icon, .anticon');
        if (iconSlot) {
          iconSlot.className = 'anticon anticon-bar-chart ant-menu-item-icon';
          iconSlot.setAttribute('aria-label', 'bar-chart');
          iconSlot.innerHTML = `
            <svg viewBox="64 64 896 896" focusable="false" data-icon="bar-chart" width="1em" height="1em" fill="currentColor" aria-hidden="true">
              <path d="M888 792H200V168c0-4.4-3.6-8-8-8h-56c-4.4 0-8 3.6-8 8v688c0 4.4 3.6 8 8 8h752c4.4 0 8-3.6 8-8v-56c0-4.4-3.6-8-8-8zm-600-80h56c4.4 0 8-3.6 8-8V560c0-4.4-3.6-8-8-8h-56c-4.4 0-8 3.6-8 8v144c0 4.4 3.6 8 8 8zm152 0h56c4.4 0 8-3.6 8-8V384c0-4.4-3.6-8-8-8h-56c-4.4 0-8 3.6-8 8v320c0 4.4 3.6 8 8 8zm152 0h56c4.4 0 8-3.6 8-8V462c0-4.4-3.6-8-8-8h-56c-4.4 0-8 3.6-8 8v242c0 4.4 3.6 8 8 8zm152 0h56c4.4 0 8-3.6 8-8V304c0-4.4-3.6-8-8-8h-56c-4.4 0-8 3.6-8 8v400c0 4.4 3.6 8 8 8z"></path>
            </svg>
          `;
        }

        const labelSlot = item.querySelector('.ant-menu-title-content');
        if (labelSlot) {
          labelSlot.textContent = 'Batch Comparison';
        }
      } else {
        item = document.createElement('li');
        item.id = 'pkm-m-sidebar-compare-item';
        item.dataset.pkmUi = '1';
        item.dataset.pkmMetrics = '1';
        item.className = 'ant-menu-item';
        item.setAttribute('role', 'menuitem');
        item.tabIndex = 0;
        item.innerHTML = `
          <span role="img" aria-label="bar-chart" class="anticon anticon-bar-chart ant-menu-item-icon">
            <svg viewBox="64 64 896 896" focusable="false" data-icon="bar-chart" width="1em" height="1em" fill="currentColor" aria-hidden="true">
              <path d="M888 792H200V168c0-4.4-3.6-8-8-8h-56c-4.4 0-8 3.6-8 8v688c0 4.4 3.6 8 8 8h752c4.4 0 8-3.6 8-8v-56c0-4.4-3.6-8-8-8zm-600-80h56c4.4 0 8-3.6 8-8V560c0-4.4-3.6-8-8-8h-56c-4.4 0-8 3.6-8 8v144c0 4.4 3.6 8 8 8zm152 0h56c4.4 0 8-3.6 8-8V384c0-4.4-3.6-8-8-8h-56c-4.4 0-8 3.6-8 8v320c0 4.4 3.6 8 8 8zm152 0h56c4.4 0 8-3.6 8-8V462c0-4.4-3.6-8-8-8h-56c-4.4 0-8 3.6-8 8v242c0 4.4 3.6 8 8 8zm152 0h56c4.4 0 8-3.6 8-8V304c0-4.4-3.6-8-8-8h-56c-4.4 0-8 3.6-8 8v400c0 4.4 3.6 8 8 8z"></path>
            </svg>
          </span>
          <span class="ant-menu-title-content">Batch Comparison</span>
        `;
      }

      item.addEventListener('click', (e) => {
        e.preventDefault();
        e.stopPropagation();
        if (comparisonViewOpen) closeComparisonView();
        else openComparisonView();
      });
      sidebarMenu.appendChild(item);
    }

    if (comparisonViewOpen) {
      item.classList.add('ant-menu-item-selected');
    } else {
      item.classList.remove('ant-menu-item-selected');
    }
  };

  // =========================================================================
  // 4.5 FIREBASE SHARED DATABASE SYNC (fully automatic, no setup)
  // =========================================================================
  // A crowd-sourced cache of lecture durations, chapter lecture counts and subject
  // names. Personal data (completed checkboxes, URLs, YouTube IDs) is never uploaded
  // and the database rules reject it anyway. Completed state stays in this browser.
  const SYNC_PULL_STALE_MS = 5 * 60 * 1000;
  const SYNC_PULL_INTERVAL_MS = 10 * 60 * 1000;
  const SYNC_BATCH_SIZE = 40;
  const MIN_LECTURE_SEC = 30;
  const MAX_LECTURE_SEC = 36000;
  const MAX_DOM_COUNT = 500;

  let syncing = false;
  let syncPending = false;
  let pushTimer = null;
  let lastPullAt = 0;
  let remoteCache = { lectures: {}, chapterTotals: {}, subjects: {} };
  let syncStatus = { state: 'idle', msg: '' };

  const isObj = (v) => Boolean(v) && typeof v === 'object' && !Array.isArray(v);
  const asStr = (v, max = 400) => (typeof v === 'string' ? v.replace(/\s+/g, ' ').trim().slice(0, max) : '');

  // Firebase keys cannot contain . $ # [ ] /  so every key is percent-encoded.
  const encodeKey = (raw) => encodeURIComponent(String(raw));

  const dbRequest = (method, path, body, query = '') => new Promise((resolve, reject) => {
    const url = `${FIREBASE_DB_URL.replace(/\/+$/, '')}/${path}.json${query}`;
    const payload = body === undefined ? undefined : JSON.stringify(body);
    const parse = (txt) => { try { return txt ? JSON.parse(txt) : null; } catch (_) { return null; } };
    const httpError = (status) => {
      const e = new Error(status === 401 || status === 403
        ? `HTTP ${status} (rejected by database rules)`
        : `HTTP ${status}`);
      e.status = status;
      return e;
    };

    if (typeof GM_xmlhttpRequest === 'function') {
      GM_xmlhttpRequest({
        method, url, data: payload, timeout: 30000,
        headers: { 'Content-Type': 'application/json' },
        onload: (r) => (r.status >= 200 && r.status < 300)
          ? resolve(parse(r.responseText))
          : reject(httpError(r.status)),
        onerror: () => reject(new Error('Network error')),
        ontimeout: () => reject(new Error('Timed out'))
      });
    } else {
      fetch(url, { method, body: payload, headers: { 'Content-Type': 'application/json' } })
        .then(async (r) => {
          if (!r.ok) throw httpError(r.status);
          resolve(parse(await r.text()));
        })
        .catch(reject);
    }
  });

  // Pull remote data into the local store. Local personal fields are never touched.
  const mergeRemote = (store, snap) => {
    let changed = false;

    // Build a lookup of existing local lectures by canonical title so remote entries
    // with minor punctuation differences (e.g. "Lecture - 01" vs "Lecture 1") update
    // the existing local entry instead of creating an untimed ghost duplicate.
    const localByCanon = new Map();
    Object.values(store.lectures).forEach((lec) => {
      if (lec && lec.subjectId && lec.chapterKey && lec.title) {
        localByCanon.set(`${lec.subjectId}::${lec.chapterKey}::${canonicalLectureKey(lec.title)}`, lec);
      }
    });

    Object.values(snap.lectures).forEach((r) => {
      if (!isObj(r)) return;
      const subjectId = asStr(r.subjectId, 200);
      const chapterKey = asStr(r.chapterKey);
      const title = asStr(r.title);
      if (!subjectId || !chapterKey || !title) return;
      const titleKey = normalizeKey(title);
      const id = `${subjectId}::${chapterKey}::${titleKey}`;
      if (r.id !== id) return;
      const sec = Number(r.seconds);
      if (!(sec >= MIN_LECTURE_SEC && sec <= MAX_LECTURE_SEC)) return;

      const canonKey = `${subjectId}::${chapterKey}::${canonicalLectureKey(title)}`;
      const cur = store.lectures[id] || localByCanon.get(canonKey);
      if (!cur) {
        const created = {
          id,
          subjectId,
          chapterId: asStr(r.chapterId, 200) || 'unknown-chapter',
          chapterKey,
          chapterName: asStr(r.chapterName) || chapterKey,
          title,
          titleKey,
          seconds: Math.round(sec),
          completed: false,
          ytId: null,
          recordingsUrl: null
        };
        store.lectures[id] = created;
        localByCanon.set(canonKey, created);
        changed = true;
      } else if (!(cur.seconds > 0)) {
        cur.seconds = Math.round(sec);
        changed = true;
      }
    });

    Object.values(snap.chapterTotals).forEach((r) => {
      if (!isObj(r)) return;
      const subjectId = asStr(r.subjectId, 200);
      const chapterKey = asStr(r.chapterKey);
      const chapterName = asStr(r.chapterName);
      const dc = Number(r.domCount);
      if (!subjectId || !chapterKey || !chapterName || !(dc > 0 && dc <= MAX_DOM_COUNT)) return;

      const tk = `${subjectId}::${chapterKey}`;
      const cur = store.chapterTotals[tk];
      if (!cur) {
        store.chapterTotals[tk] = {
          subjectId,
          chapterId: asStr(r.chapterId, 200) || 'unknown-chapter',
          chapterKey,
          chapterName,
          domCount: Math.floor(dc)
        };
        changed = true;
      } else if (dc > cur.domCount) {
        cur.domCount = Math.floor(dc);
        changed = true;
      }
    });

    Object.values(snap.subjects).forEach((r) => {
      if (!isObj(r)) return;
      const subjectId = asStr(r.subjectId, 200);
      const title = asStr(r.title, 200);
      if (!subjectId || !title) return;
      const meta = parseSubjectMeta(title);
      const remoteYear = (r.batchYear === '25-26' || r.batchYear === '26-27') ? r.batchYear : null;
      const category = asStr(r.category, 200) || null;

      const cur = store.subjects[subjectId];
      if (!cur) {
        store.subjects[subjectId] = {
          subjectId,
          title: meta.title,
          baseTitle: meta.baseTitle,
          baseKey: meta.baseKey,
          batchYear: remoteYear || meta.batchYear,
          category,
          url: null
        };
        changed = true;
      } else {
        const bestYear = remoteYear || meta.batchYear;
        if (!cur.batchYear && bestYear) {
          cur.batchYear = bestYear;
          changed = true;
        }
        if (bestYear && !/\b(?:25\s*[-/]\s*26|26\s*[-/]\s*27)\b/.test(cur.title) && /\b(?:25\s*[-/]\s*26|26\s*[-/]\s*27)\b/.test(meta.title)) {
          cur.title = meta.title;
          cur.baseTitle = meta.baseTitle;
          cur.baseKey = meta.baseKey;
          changed = true;
        }
        if (!cur.category && category) {
          cur.category = category;
          changed = true;
        }
      }
    });

    return changed;
  };

  // Build only the writes the rules will accept, so one denied path can't fail the batch.
  const buildPushEntries = (store, remote) => {
    const entries = [];

    Object.values(store.lectures).forEach((lec) => {
      if (!lec || typeof lec.id !== 'string' || typeof lec.title !== 'string') return;
      const sec = Number(lec.seconds);
      if (!(sec >= MIN_LECTURE_SEC && sec <= MAX_LECTURE_SEC)) return;
      const k = encodeKey(lec.id);
      if (k.length > 700) return;
      const r = remote.lectures[k];
      if (isObj(r) && Number(r.seconds) > 0) return;
      entries.push([`lectures/${k}`, {
        id: lec.id,
        subjectId: lec.subjectId,
        chapterId: lec.chapterId || 'unknown-chapter',
        chapterKey: lec.chapterKey,
        chapterName: lec.chapterName || lec.chapterKey,
        title: lec.title,
        titleKey: lec.titleKey || normalizeKey(lec.title),
        seconds: Math.round(sec)
      }]);
    });

    Object.entries(store.chapterTotals).forEach(([tk, ct]) => {
      if (!ct || typeof ct.subjectId !== 'string' || typeof ct.chapterKey !== 'string' || typeof ct.chapterName !== 'string') return;
      const dc = Number(ct.domCount);
      if (!(dc > 0 && dc <= MAX_DOM_COUNT)) return;
      const k = encodeKey(tk);
      if (k.length > 700) return;
      const r = remote.chapterTotals[k];
      if (isObj(r) && Number(r.domCount) >= dc) return;
      entries.push([`chapterTotals/${k}`, {
        subjectId: ct.subjectId,
        chapterId: ct.chapterId || 'unknown-chapter',
        chapterKey: ct.chapterKey,
        chapterName: ct.chapterName,
        domCount: dc
      }]);
    });

    Object.values(store.subjects).forEach((sub) => {
      if (!sub || typeof sub.subjectId !== 'string' || typeof sub.title !== 'string') return;
      if (!sub.batchYear || sub.title.length > 200) return;
      const k = encodeKey(sub.subjectId);
      if (k.length > 700) return;
      const r = remote.subjects[k];
      if (isObj(r) && typeof r.title === 'string') return;
      const v = {
        subjectId: sub.subjectId,
        title: sub.title,
        baseTitle: sub.baseTitle || sub.title,
        baseKey: sub.baseKey || normalizeKey(sub.title),
        batchYear: sub.batchYear
      };
      if (sub.category) v.category = sub.category;
      entries.push([`subjects/${k}`, v]);
    });

    return entries;
  };

  // Multi-path PATCH is atomic, so if a chunk is rejected we bisect to isolate the bad entry.
  const pushEntries = async (entries) => {
    let pushed = 0;
    let rejected = 0;

    const remember = (path, value) => {
      const i = path.indexOf('/');
      remoteCache[path.slice(0, i)][path.slice(i + 1)] = value;
    };

    const send = async (chunk) => {
      if (!chunk.length) return;
      try {
        await dbRequest('PATCH', '', Object.fromEntries(chunk), '?print=silent');
        chunk.forEach(([p, v]) => remember(p, v));
        pushed += chunk.length;
      } catch (err) {
        const denied = [400, 401, 403, 412].includes(err.status);
        if (!denied) throw err;
        if (chunk.length === 1) {
          rejected += 1;
          remember(chunk[0][0], chunk[0][1]);
          if (rejected >= 20 && pushed === 0) {
            throw new Error('Database keeps rejecting writes (check rules)');
          }
          return;
        }
        const mid = Math.ceil(chunk.length / 2);
        await send(chunk.slice(0, mid));
        await send(chunk.slice(mid));
      }
    };

    for (let i = 0; i < entries.length; i += SYNC_BATCH_SIZE) {
      await send(entries.slice(i, i + SYNC_BATCH_SIZE));
    }
    return { pushed, rejected };
  };

  // Reconstruct missing chapterTotals and subject entries from local lectures before pushing
  const repairAndBackfillStore = (store) => {
    let changed = false;
    const countsByChapter = new Map();

    Object.values(store.lectures || {}).forEach((lec) => {
      if (!lec || !lec.subjectId || !lec.chapterKey) return;
      if (!lec.titleKey && lec.title) {
        lec.titleKey = normalizeKey(lec.title);
        changed = true;
      }

      const tk = `${lec.subjectId}::${lec.chapterKey}`;
      const prevInfo = countsByChapter.get(tk) || {
        count: 0,
        subjectId: lec.subjectId,
        chapterId: lec.chapterId || 'unknown-chapter',
        chapterKey: lec.chapterKey,
        chapterName: lec.chapterName || lec.chapterKey
      };
      prevInfo.count += 1;
      countsByChapter.set(tk, prevInfo);

      if (!store.subjects[lec.subjectId] && lec.recordingsUrl) {
        try {
          const u = new URL(lec.recordingsUrl);
          const rawSub = u.searchParams.get('subject');
          if (rawSub) {
            const meta = parseSubjectMeta(rawSub);
            store.subjects[lec.subjectId] = {
              subjectId: lec.subjectId,
              title: meta.title,
              baseTitle: meta.baseTitle,
              baseKey: meta.baseKey,
              batchYear: meta.batchYear,
              category: null,
              url: null
            };
            changed = true;
          }
        } catch (_) {}
      }
    });

    countsByChapter.forEach((info, tk) => {
      const existing = store.chapterTotals[tk];
      if (!existing) {
        store.chapterTotals[tk] = {
          subjectId: info.subjectId,
          chapterId: info.chapterId,
          chapterKey: info.chapterKey,
          chapterName: info.chapterName,
          domCount: info.count
        };
        changed = true;
      } else if (info.count > Number(existing.domCount || 0)) {
        existing.domCount = info.count;
        changed = true;
      }
    });

    return changed;
  };

  const importBackupJsonFile = () => {
    const input = document.createElement('input');
    input.type = 'file';
    input.accept = '.json,application/json';
    input.onchange = async () => {
      const file = input.files?.[0];
      if (!file) return;
      try {
        const text = await file.text();
        const parsed = JSON.parse(text);
        if (!isObj(parsed)) throw new Error('Invalid JSON structure');

        const store = loadStore();
        const snap = {
          lectures: isObj(parsed.lectures) ? parsed.lectures : {},
          chapterTotals: isObj(parsed.chapterTotals) ? parsed.chapterTotals : {},
          subjects: isObj(parsed.subjects) ? parsed.subjects : {}
        };

        // Also preserve completed flags if present in the imported backup
        Object.values(snap.lectures).forEach((r) => {
          if (!isObj(r) || !r.subjectId || !r.chapterKey || !r.title) return;
          const id = `${r.subjectId}::${r.chapterKey}::${normalizeKey(r.title)}`;
          const sec = Number(r.seconds);
          const prev = store.lectures[id];
          store.lectures[id] = {
            id,
            subjectId: r.subjectId,
            chapterId: r.chapterId || prev?.chapterId || 'unknown-chapter',
            chapterKey: r.chapterKey,
            chapterName: r.chapterName || prev?.chapterName || r.chapterKey,
            title: r.title,
            titleKey: normalizeKey(r.title),
            seconds: (sec >= MIN_LECTURE_SEC && sec <= MAX_LECTURE_SEC) ? Math.round(sec) : (prev?.seconds || null),
            completed: Boolean(r.completed || prev?.completed),
            ytId: r.ytId || prev?.ytId || null,
            recordingsUrl: r.recordingsUrl || prev?.recordingsUrl || null
          };
        });

        mergeRemote(store, snap);
        repairAndBackfillStore(store);
        sanitizeStore(store);
        gmWriteJson(STORAGE_KEY, store);
        window.dispatchEvent(new CustomEvent('physiko-store-updated'));

        // Reset remoteCache so every entry in the imported file is verified & pushed to Firebase
        remoteCache = { lectures: {}, chapterTotals: {}, subjects: {} };
        lastPullAt = 0;
        await cloudSync(true);
      } catch (err) {
        syncStatus = { state: 'error', msg: `Import failed: ${err?.message || err}` };
        paintSyncBadge();
      }
    };
    input.click();
  };

  const refreshDoneCheckboxes = (store) => {
    document.querySelectorAll('main .ant-card').forEach((card) => {
      const row = card.querySelector('.ant-card-body > .flex') || card.querySelector('.ant-card-body');
      const cb = row?.querySelector('label input[type="checkbox"]');
      if (cb) {
        const lec = store.lectures[cb.dataset.lectureId];
        if (lec && cb.checked !== Boolean(lec.completed)) cb.checked = Boolean(lec.completed);
      }
    });
  };

  const paintSyncBadge = () => {
    const pill = [...document.body.children].find((el) => el.dataset?.pkmMetricsSyncPill === '1');
    if (!pill) return;
    const dark = isDarkThemeActive();
    const primaryColor = getPrimaryColor();
    pill.style.backgroundColor = dark ? '#161b22' : '#ffffff';
    pill.style.borderColor = dark ? '#2d3748' : '#e5e7eb';
    pill.style.boxShadow = dark ? '0 2px 8px rgba(0,0,0,.45)' : '0 1px 4px rgba(0,0,0,.12)';
    const map = {
      idle: ['☁ Sync', dark ? '#9ca3af' : '#6b7280'],
      syncing: ['☁ Syncing…', dark ? '#9ca3af' : '#6b7280'],
      ok: ['☁ Synced', primaryColor],
      error: ['☁ Sync failed', dark ? '#f87171' : '#b91c1c']
    };
    const [label, color] = map[syncStatus.state] || map.idle;
    if (pill.textContent !== label) pill.textContent = label;
    pill.style.color = color;
    pill.title = (syncStatus.msg ? syncStatus.msg + '\n' : '') + 'Click to sync now';
  };

  const ensureSyncBadge = () => {
    if (!isDomInjectionAllowed()) return;
    if (!document.body) return;
    const existing = [...document.body.children].find((el) => el.dataset?.pkmMetricsSyncPill === '1');
    if (existing) {
      paintSyncBadge();
      return;
    }

    const pill = document.createElement('div');
    pill.className = 'pkm-m-sync-pill';
    pill.dataset.pkmUi = '1';
    pill.dataset.pkmMetrics = '1';
    pill.dataset.pkmMetricsSyncPill = '1';
    pill.style.cssText = 'position:fixed;right:14px;bottom:14px;z-index:99999;display:inline-flex;align-items:center;padding:5px 11px;border-radius:9999px;background:#fff;border:1px solid #e5e7eb;box-shadow:0 1px 4px rgba(0,0,0,.12);font-size:12px;font-weight:600;user-select:none;cursor:pointer;';
    pill.addEventListener('click', () => cloudSync(true));
    document.body.appendChild(pill);
    paintSyncBadge();
  };

  const cloudSync = async (forcePull = false) => {
    if (syncing) { syncPending = true; return; }
    syncing = true;
    syncStatus = { state: 'syncing', msg: '' };
    paintSyncBadge();

    try {
      if (forcePull || !lastPullAt || Date.now() - lastPullAt > SYNC_PULL_STALE_MS) {
        const remote = await dbRequest('GET', '');
        remoteCache = {
          lectures: isObj(remote?.lectures) ? remote.lectures : {},
          chapterTotals: isObj(remote?.chapterTotals) ? remote.chapterTotals : {},
          subjects: isObj(remote?.subjects) ? remote.subjects : {}
        };
        lastPullAt = Date.now();

        // No awaits between loadStore and the local write, so local changes can't be lost.
        const store = loadStore();
        const pulled = mergeRemote(store, remoteCache);
        const repaired = repairAndBackfillStore(store);
        if (pulled || repaired) {
          sanitizeStore(store);
          gmWriteJson(STORAGE_KEY, store);
          window.dispatchEvent(new CustomEvent('physiko-store-updated'));
        }
      } else {
        const store = loadStore();
        if (repairAndBackfillStore(store)) {
          gmWriteJson(STORAGE_KEY, store);
        }
      }

      const entries = buildPushEntries(loadStore(), remoteCache);
      const res = await pushEntries(entries);
      sendInstallHeartbeat();
      syncStatus = {
        state: 'ok',
        msg: `Last synced ${new Date().toLocaleTimeString()} · uploaded ${res.pushed}` +
          (res.rejected ? ` · ${res.rejected} skipped by rules` : '')
      };
    } catch (err) {
      syncStatus = { state: 'error', msg: String(err?.message || err) };
    } finally {
      syncing = false;
      paintSyncBadge();
      if (syncPending) { syncPending = false; schedulePush(); }
    }
  };

  const INSTALL_ID_KEY = 'physikomatics_install_id_v1';
  let lastHeartbeatAt = 0;
  let hiddenGraceTimer = null;
  const scriptBootAt = Date.now();
  let hbState = {
    userName: '',
    version: '',
    updatedAt: 0,
    updatedAtText: '',
    theme: '',
    dbKey: '',
    statusText: ''
  };
  const getInstallId = () => {
    try {
      let id = gmReadJson(INSTALL_ID_KEY, null);
      if (!id) {
        id = (typeof crypto !== 'undefined' && crypto.randomUUID)
          ? crypto.randomUUID()
          : `${Date.now().toString(36)}-${Math.random().toString(36).slice(2, 10)}`;
        gmWriteJson(INSTALL_ID_KEY, id);
      }
      return String(id);
    } catch (_) {
      return '';
    }
  };

  // Sanitize characters disallowed in Firebase RTDB keys (. $ # [ ] /)
  const sanitizeFirebaseKey = (raw) =>
    String(raw || '')
      .replace(/\./g, '_')
      .replace(/[$#\[\]/\\]/g, '-')
      .replace(/\s+/g, ' ')
      .trim()
      .slice(0, 140);

  // Extract public display name exclusively from portal's localStorage/sessionStorage user JSON or JWT claims.
  const getStoredAuthUserName = () => {
    const seen = new WeakSet();
    const pickName = (obj, depth = 0) => {
      if (!obj || typeof obj !== 'object' || depth > 4 || seen.has(obj)) return '';
      seen.add(obj);

      const directKeys = ['name', 'fullName', 'full_name', 'studentName', 'student_name', 'displayName', 'userName', 'username'];
      for (const key of directKeys) {
        if (typeof obj[key] === 'string') {
          const clean = obj[key].replace(/\s+/g, ' ').trim();
          if (!isInvalidUserName(clean) && !/@/.test(clean)) return clean.slice(0, 120);
        }
      }

      if (typeof obj.firstName === 'string' && typeof obj.lastName === 'string') {
        const combined = `${obj.firstName} ${obj.lastName}`.replace(/\s+/g, ' ').trim();
        if (!isInvalidUserName(combined) && !/@/.test(combined)) return combined.slice(0, 120);
      }

      for (const val of Object.values(obj)) {
        if (val && typeof val === 'object') {
          const nested = pickName(val, depth + 1);
          if (nested) return nested;
        }
      }
      return '';
    };

    const scanStorage = (storage) => {
      try {
        for (let i = 0; i < storage.length; i++) {
          const k = storage.key(i);
          if (!k || k === 'theme') continue;
          const raw = storage.getItem(k);
          if (!raw || raw.length > 16000) continue;

          try {
            const parsed = JSON.parse(raw);
            const found = pickName(parsed);
            if (found) return found;
          } catch (_) {}

          const token = raw.replace(/^["']|["']$/g, '').trim();
          const parts = token.split('.');
          if (parts.length === 3 && parts[1].length >= 10) {
            try {
              const b64 = parts[1].replace(/-/g, '+').replace(/_/g, '/');
              const padded = b64 + '='.repeat((4 - (b64.length % 4)) % 4);
              const payload = JSON.parse(atob(padded));
              const found = pickName(payload);
              if (found) return found;
            } catch (_) {}
          }
        }
      } catch (_) {}
      return '';
    };

    return scanStorage(window.localStorage) || scanStorage(window.sessionStorage);
  };

  const formatHumanTimestamp = (ms) => {
    try {
      return new Date(ms).toLocaleString('en-GB', {
        day: '2-digit',
        month: 'short',
        year: 'numeric',
        hour: '2-digit',
        minute: '2-digit',
        hour12: true
      });
    } catch (_) {
      return new Date(ms).toISOString();
    }
  };

  const formatLastOnlineTimestamp = (ms) => {
    try {
      const d = new Date(ms);
      const now = new Date();
      const isToday =
        d.getFullYear() === now.getFullYear() &&
        d.getMonth() === now.getMonth() &&
        d.getDate() === now.getDate();

      if (isToday) {
        return d.toLocaleTimeString('en-GB', {
          hour: '2-digit',
          minute: '2-digit',
          hour12: true
        });
      }
      return formatHumanTimestamp(ms);
    } catch (_) {
      return formatHumanTimestamp(ms);
    }
  };

  const getDeviceType = () => {
    try {
      if (navigator.userAgentData && typeof navigator.userAgentData.mobile === 'boolean') {
        return navigator.userAgentData.mobile ? 'Mobile' : 'Desktop';
      }
      return /Android|webOS|iPhone|iPad|iPod|BlackBerry|IEMobile|Opera Mini|Mobile/i.test(navigator.userAgent || '')
        ? 'Mobile'
        : 'Desktop';
    } catch (_) {
      return 'Unknown';
    }
  };

  const getPortalTheme = () => {
    try {
      const raw = window.localStorage.getItem('theme');
      if (raw && typeof raw === 'string') {
        return raw.replace(/^["']|["']$/g, '').trim().slice(0, 40) || 'Unknown';
      }
    } catch (_) {}
    return 'Unknown';
  };

  const sendInstallHeartbeat = (forceOffline = false) => {
    const rawId = getInstallId();
    if (!rawId) return;
    const now = Date.now();

    // Skip auth/login routes only; allow mobile/collapsed layouts where <header> differs
    const isAuthRoute = /^\/(login|signin|register|signup|auth|forgot-password)/i.test(window.location.pathname);
    if (!forceOffline && isAuthRoute) return;

    const version = (typeof GM_info !== 'undefined' && GM_info?.script?.version) ? String(GM_info.script.version) : '5.3.7';
    const cachedName = !isInvalidUserName(hbState.userName) ? hbState.userName : '';
    const liveName = cachedName || getStoredAuthUserName();
    const resolvedName = !isInvalidUserName(liveName) ? liveName : '';
    const hasVerifiedName = !isInvalidUserName(resolvedName);

    const rawTheme = getPortalTheme();
    const resolvedTheme = (rawTheme && rawTheme !== 'Unknown') ? rawTheme : (hbState.theme && hbState.theme !== 'Unknown' ? hbState.theme : 'Unknown');
    const nameChanged = Boolean(hasVerifiedName && hbState.userName !== resolvedName);
    const versionChanged = hbState.version !== version;
    const themeChanged = Boolean(resolvedTheme !== 'Unknown' && hbState.theme !== resolvedTheme);

    const updatedAt = (versionChanged || !hbState.updatedAt) ? now : hbState.updatedAt;
    const updatedAtText = (versionChanged || !hbState.updatedAtText) ? formatHumanTimestamp(updatedAt) : hbState.updatedAtText;
    const device = getDeviceType();

    // Keep UUID as key until a valid name is captured; reuse resolved Desktop / Desktop 2 key if already assigned
    const baseDbKey = hasVerifiedName ? buildNamedInstallKey(resolvedName, device, 1) : rawId;
    const dbKey = hasVerifiedName
      ? (hbState.dbKey && hbState.dbKey.startsWith(`${sanitizeFirebaseKey(resolvedName)} (${sanitizeFirebaseKey(device)}`) ? hbState.dbKey : baseDbKey)
      : rawId;
    const keyChanged = Boolean(hbState.dbKey && hbState.dbKey !== dbKey);

    const statusText = forceOffline ? `Last seen: ${formatLastOnlineTimestamp(now)}` : 'Online';
    const wentOffline = forceOffline && hbState.statusText === 'Online';
    const cameOnline = !forceOffline && hbState.statusText && hbState.statusText !== 'Online';

    // Poll every 10s while name is still Unknown/invalid; once verified, check every DELAY_HEARTBEAT_ACTIVE_MS
    const cooldownMs = !hasVerifiedName ? 10 * 1000 : DELAY_HEARTBEAT_ACTIVE_MS;
    if (!wentOffline && !cameOnline && !nameChanged && !versionChanged && !themeChanged && !keyChanged && now - lastHeartbeatAt < cooldownMs) return;

    const prevKey = hbState.dbKey;
    lastHeartbeatAt = now;
    hbState = {
      userName: resolvedName,
      version,
      updatedAt,
      updatedAtText,
      theme: resolvedTheme,
      dbKey,
      statusText
    };

    const payload = hasVerifiedName
      ? {
          '01_status': statusText,
          '02_theme': resolvedTheme,
          '03_DateUpdated': updatedAtText,
          deviceId: rawId,
          version,
          lastSeen: now
        }
      : {
          '01_name': 'Unknown',
          '02_device': device,
          '03_version': version,
          '04_status': statusText,
          '05_theme': resolvedTheme,
          '06_DateUpdated': updatedAtText,
          deviceId: rawId,
          lastSeen: now
        };

    if (forceOffline) {
      try {
        fetch(`${FIREBASE_DB_URL.replace(/\/+$/, '')}/stats/installs/${encodeKey(dbKey)}.json?print=silent`, {
          method: 'PUT',
          body: JSON.stringify(payload),
          headers: { 'Content-Type': 'application/json' },
          keepalive: true
        }).catch(() => {});
      } catch (_) {}
      return;
    }

    const writeInstallEntry = async () => {
      let targetKey = dbKey;

      // If this is a named key, check /stats/installs so a 2nd Desktop/Mobile with a different deviceId
      // registers as "Name (Desktop 2)" instead of overwriting "Name (Desktop)".
      if (hasVerifiedName) {
        try {
          const allInstalls = await dbRequest('GET', 'stats/installs');
          if (isObj(allInstalls)) {
            const cleanName = sanitizeFirebaseKey(resolvedName);
            const cleanDev = sanitizeFirebaseKey(device);
            const prefix = `${cleanName} (${cleanDev}`;

            // 1. Check if this exact deviceId already has a numbered slot
            const existingEntry = Object.entries(allInstalls).find(
              ([k, v]) => k.startsWith(prefix) && isObj(v) && v.deviceId === rawId
            );
            if (existingEntry) {
              targetKey = existingEntry[0];
            } else {
              // 2. Otherwise pick the lowest unused slot: "Name (Desktop)", "Name (Desktop 2)", etc.
              let slot = 1;
              while (true) {
                const candidate = buildNamedInstallKey(resolvedName, device, slot);
                const occupant = allInstalls[candidate];
                if (!occupant || !isObj(occupant) || occupant.deviceId === rawId) {
                  targetKey = candidate;
                  break;
                }
                slot += 1;
              }
            }
            hbState.dbKey = targetKey;
          }
        } catch (_) {}
      }

      await dbRequest('PUT', `stats/installs/${encodeKey(targetKey)}`, payload, '?print=silent');

      // Clean up the temporary UUID key once promoted to "Name (Device)"
      if (hasVerifiedName) {
        const oldKeys = new Set([prevKey === rawId ? rawId : '', rawId].filter((k) => k && k !== targetKey));
        oldKeys.forEach((oldK) => {
          dbRequest('DELETE', `stats/installs/${encodeKey(oldK)}`, undefined, '?print=silent').catch(() => {});
        });
      }
    };

    writeInstallEntry().catch((err) => {
      console.warn('[Physiko Heartbeat] Firebase write failed:', err?.message || err);
    });
  };

  const schedulePush = () => {
    clearTimeout(pushTimer);
    pushTimer = setTimeout(() => cloudSync(false), SYNC_PUSH_DEBOUNCE_MS);
  };

  if (typeof GM_registerMenuCommand === 'function') {
    GM_registerMenuCommand('Physikomatics: sync now', () => cloudSync(true));
    GM_registerMenuCommand('Physikomatics: import JSON & upload to cloud', () => importBackupJsonFile());
  }

  setInterval(() => {
    if (!document.hidden) {
      cloudSync(true);
      sendInstallHeartbeat(false);
    }
  }, SYNC_PULL_INTERVAL_MS);
  setInterval(() => {
    if (!document.hidden) sendInstallHeartbeat(false);
  }, DELAY_HEARTBEAT_ACTIVE_MS);
  document.addEventListener('visibilitychange', () => {
    if (document.hidden) {
      clearTimeout(hiddenGraceTimer);
      hiddenGraceTimer = setTimeout(() => {
        if (document.hidden) sendInstallHeartbeat(true);
      }, DELAY_HIDDEN_OFFLINE_GRACE_MS);
    } else {
      clearTimeout(hiddenGraceTimer);
      hiddenGraceTimer = null;
      sendInstallHeartbeat(false);
      cloudSync(false);
    }
  });
  window.addEventListener('pagehide', () => {
    clearTimeout(hiddenGraceTimer);
    sendInstallHeartbeat(true);
  });
  window.addEventListener('beforeunload', () => {
    clearTimeout(hiddenGraceTimer);
    sendInstallHeartbeat(true);
  });

  // =========================================================================
  // 5. MAIN ENTRY & OBSERVERS
  // =========================================================================
  const run = () => {
    const domAllowed = isDomInjectionAllowed();
    if (domAllowed) {
      ensureSyncBadge();
      ensureSidebarComparisonItem();
    }
    sendInstallHeartbeat();
    const store = loadStore();
    const metaChanged = syncSubjectMetadata(store);
    const listChanged = !comparisonViewOpen && syncRecordingsList(store);
    const probeChanged = !comparisonViewOpen && probeOpenedLectureEmbeds(store);
    if (metaChanged || listChanged || probeChanged) {
      sanitizeStore(store);
      saveStore(store);
    }
    if (!domAllowed) return;
    if (comparisonViewOpen) {
      renderComparisonView();
      return;
    }
    renderChapterMetrics(store);
  };

  sendInstallHeartbeat();
  setTimeout(() => { run(); cloudSync(true); }, DELAY_INITIAL_RUN_MS);

  const onStoreChanged = () => {
    const s = loadStore();
    refreshDoneCheckboxes(s);
    if (comparisonViewOpen) renderComparisonView();
    else renderChapterMetrics(s);
  };
  window.addEventListener('physiko-store-updated', onStoreChanged);

  // Passive URL polling instead of wrapping history.pushState / replaceState
  setInterval(() => {
    const currentUrl = window.location.href;
    if (currentUrl !== lastKnownUrl) {
      lastKnownUrl = currentUrl;
      if (comparisonViewOpen) comparisonViewOpen = false;
      setTimeout(run, DELAY_HISTORY_NAV_MS);
    }
  }, 500);

  window.addEventListener('popstate', () => {
    lastKnownUrl = window.location.href;
    if (comparisonViewOpen) closeComparisonView();
    setTimeout(run, DELAY_HISTORY_NAV_MS);
  });


  let timer = null;
  new MutationObserver((mutations) => {
    const hasExternalChange = mutations.some((m) => {
      if (m.target?.nodeType === 1 && m.target.closest('[data-pkm-ui]')) return false;
      const nodes = [...m.addedNodes, ...m.removedNodes];
      if (!nodes.length) return false;
      return nodes.some((n) => n.nodeType !== 1 || (!n.hasAttribute('data-pkm-ui') && !n.closest('[data-pkm-ui]')));
    });
    if (!hasExternalChange) return;

    clearTimeout(timer);
    timer = setTimeout(run, DELAY_MUTATION_DEBOUNCE_MS);
  }).observe(document.body, { childList: true, subtree: true });
})();
