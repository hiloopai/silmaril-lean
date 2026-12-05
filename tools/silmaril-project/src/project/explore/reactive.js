// ---------- reactive core: signals, SWR query cache, theme manager & Cmd+K command palette ----------
const ExploreSignals = (() => {
  let activeEffect = null;
  let batchDepth = 0;
  const pendingEffects = new Set();

  function flush() {
    if (batchDepth > 0) return;
    while (pendingEffects.size > 0) {
      const next = [...pendingEffects];
      pendingEffects.clear();
      for (const fn of next) fn();
    }
  }

  function signal(initialValue) {
    let value = initialValue;
    const subs = new Set();
    return {
      get value() {
        if (activeEffect) subs.add(activeEffect);
        return value;
      },
      set value(next) {
        if (Object.is(value, next)) return;
        value = next;
        for (const fn of subs) pendingEffects.add(fn);
        flush();
      },
      peek() { return value; },
      subscribe(fn) { subs.add(fn); return () => subs.delete(fn); },
    };
  }

  function effect(fn) {
    const runner = () => {
      const prev = activeEffect;
      activeEffect = runner;
      try { fn(); } finally { activeEffect = prev; }
    };
    runner();
    return () => pendingEffects.delete(runner);
  }

  function batch(fn) {
    batchDepth++;
    try { return fn(); } finally { batchDepth--; flush(); }
  }

  return Object.freeze({ signal, effect, batch });
})();

// ---------- SWR query cache, request deduplication, latest-wins & optional shard hydration ----------
const ExploreQueryCache = (() => {
  const stats = ExploreSignals.signal({ hits: 0, misses: 0, lastMs: 0, active: 0 });
  let currentCache = new Map();
  let currentInflight = new Map();
  let shardManifestLoaded = false;
  const loadedViewShards = new Set();

  function cloneRows(rows) {
    if (!Array.isArray(rows)) return rows;
    return rows.map((r) => (r && typeof r === "object" && !(r instanceof Uint8Array) ? Object.assign({}, r) : r));
  }

  function cacheKey(sql, params) {
    const normSql = String(sql).trim();
    if (!params || !params.length) return normSql;
    return normSql + "\u0000" + JSON.stringify(params);
  }

  function hasShardsEnabled() {
    return Boolean((typeof PROJECT_META !== "undefined" && PROJECT_META && PROJECT_META.hasShards) || window.__EXPLORE_SHARDS__);
  }

  async function hydrateBootstrapShard() {
    if (!hasShardsEnabled() || shardManifestLoaded) return;
    shardManifestLoaded = true;
    try {
      const r = await fetch("data/bootstrap.json");
      if (!r.ok) return;
      const doc = await r.json();
      if (doc && doc.queries && typeof doc.queries === "object") {
        for (const [k, rows] of Object.entries(doc.queries)) {
          if (Array.isArray(rows)) currentCache.set(k, rows);
        }
      }
    } catch { /* fallback cleanly to live SQLite Range queries */ }
  }

  async function hydrateViewShard(viewId) {
    if (!hasShardsEnabled() || !viewId || loadedViewShards.has(viewId)) return;
    loadedViewShards.add(viewId);
    try {
      const r = await fetch("data/views/" + encodeURIComponent(viewId) + ".json");
      if (!r.ok) return;
      const doc = await r.json();
      if (doc && doc.queries && typeof doc.queries === "object") {
        for (const [k, rows] of Object.entries(doc.queries)) {
          if (Array.isArray(rows)) currentCache.set(k, rows);
        }
      }
    } catch { /* fallback cleanly to live SQLite Range queries */ }
  }

  function wrapBackend(b) {
    if (!b || b.__silWrapped) return b;
    const rawQuery = b.query.bind(b);
    const cache = new Map();
    const inflight = new Map();
    currentCache = cache;
    currentInflight = inflight;
    shardManifestLoaded = false;
    loadedViewShards.clear();

    b.query = async (sql, params) => {
      if (b.changed && b.changed()) {
        cache.clear();
        inflight.clear();
        throw b.changed();
      }
      // Do not cache when VFS trace profiling is actively asserting raw read events on arbitrary tail queries
      const bypassCache = PARAMS.get("cache") === "off" || (PARAMS.get("vfs-profile") === "1" && /\btail\b/i.test(sql));
      const key = cacheKey(sql, params);
      if (!bypassCache && cache.has(key)) {
        const cur = stats.peek();
        stats.value = { hits: cur.hits + 1, misses: cur.misses, lastMs: 0.1, active: cur.active };
        return cloneRows(cache.get(key));
      }
      if (!bypassCache && inflight.has(key)) {
        return inflight.get(key).then(cloneRows);
      }
      const t0 = performance.now();
      const cur0 = stats.peek();
      stats.value = { hits: cur0.hits, misses: cur0.misses + 1, lastMs: cur0.lastMs, active: cur0.active + 1 };
      const p = rawQuery(sql, params).then(
        (rows) => {
          const dt = performance.now() - t0;
          inflight.delete(key);
          if (!bypassCache && (!b.changed || !b.changed()) && Array.isArray(rows) && rows.length <= 25000) {
            cache.set(key, rows);
          }
          const c = stats.peek();
          stats.value = { hits: c.hits, misses: c.misses, lastMs: Number(dt.toFixed(1)), active: Math.max(0, c.active - 1) };
          return rows;
        },
        (err) => {
          inflight.delete(key);
          if (b.changed && b.changed()) cache.clear();
          const c = stats.peek();
          stats.value = { hits: c.hits, misses: c.misses, lastMs: c.lastMs, active: Math.max(0, c.active - 1) };
          throw err;
        }
      );
      if (!bypassCache) inflight.set(key, p);
      return p.then(cloneRows);
    };

    b.__silWrapped = true;
    b.__silClearCache = () => { cache.clear(); inflight.clear(); };
    hydrateBootstrapShard();
    return b;
  }

  async function prefetchView(viewId) {
    if (!be || !window.explore?.ready || (be.changed && be.changed())) return;
    try {
      await hydrateViewShard(viewId);
      if (viewId === "progress" && tables.has("problems") && tables.has("edges")) {
        const idx = await problemIndex();
        const groups = idx.list ? idx.list.filter((e) => e.kind === "group").map((e) => e.name) : [];
        const stdPh = LEAN_STANDARD_AXIOMS.map(() => "?").join(", ");
        await Promise.all([
          q("SELECT name FROM problems WHERE detached = 1"),
          tables.has("answer_axioms") && tables.has("answers")
            ? q(
                `SELECT a.problem FROM answers a JOIN answer_axioms x ON x.decl = a.decl WHERE a.problem < 'silmaril.wasm_wast.' AND x.axiom NOT IN (${stdPh}) ` +
                `UNION SELECT a.problem FROM answers a JOIN answer_axioms x ON x.decl = a.decl WHERE a.problem >= 'silmaril.wasm_wast/' AND x.axiom NOT IN (${stdPh})`,
                LEAN_STANDARD_AXIOMS.concat(LEAN_STANDARD_AXIOMS)
              )
            : Promise.resolve([]),
          groups.length ? inChunks("SELECT record_name AS parent, group_concat(child, ' ') AS children FROM edges WHERE record_kind = 'children' AND record_name IN ($) GROUP BY record_name", groups) : Promise.resolve([]),
        ]);
      } else if (viewId === "corpus" && tables.has("corpus_artifacts")) {
        await Promise.all([
          q("SELECT key,value FROM corpus_meta WHERE key LIKE '%_statements'"),
          q("SELECT id,project,version,target,optimization,stripping,name,sha256,json_extract(metadata,'$.build.configuration') configuration,json_extract(metadata,'$.lean_status') lean_status,json_extract(metadata,'$.functional_equivalence_statements') equivalence_statements,json_extract(metadata,'$.contextual_c_to_elf_statements') tv_statements FROM corpus_artifacts ORDER BY project,version,target,optimization,stripping,name LIMIT 1001"),
        ]);
      } else if ((viewId === "logics" || viewId === "logic-graph") && tables.has("institutions")) {
        await Promise.all([
          q("SELECT * FROM institutions ORDER BY name LIMIT 5000"),
          q("SELECT * FROM rooms ORDER BY name LIMIT 5000"),
          q("SELECT * FROM comorphisms ORDER BY name LIMIT 5000"),
          q("SELECT * FROM morphisms ORDER BY name LIMIT 5000"),
          q("SELECT * FROM corridors ORDER BY name LIMIT 5000"),
          q("SELECT * FROM logic_facts ORDER BY kind, edge, pos LIMIT 5000"),
          q("SELECT * FROM logic_edge_kinds LIMIT 5000"),
        ]);
      }
    } catch { /* ignore prefetch errors */ }
  }

  return Object.freeze({
    wrapBackend,
    hydrateBootstrapShard,
    hydrateViewShard,
    prefetchView,
    stats,
    clear: () => { currentCache.clear(); currentInflight.clear(); },
  });
})();

// ---------- theme manager (effect.website dark obsidian default + crisp light toggle) ----------
const ExploreTheme = (() => {
  const STORAGE_KEY = "silmaril-explore-theme";
  let initial = "dark";
  try {
    const saved = localStorage.getItem(STORAGE_KEY);
    if (saved === "light" || saved === "dark") initial = saved;
  } catch { /* ignore storage errors */ }

  const current = ExploreSignals.signal(initial);

  function applyTheme(t) {
    document.documentElement.setAttribute("data-theme", t);
    const btn = document.getElementById("theme-toggle");
    if (btn) {
      btn.setAttribute("aria-label", t === "dark" ? "Switch to light theme" : "Switch to dark theme");
      btn.setAttribute("title", t === "dark" ? "Switch to light mode" : "Switch to dark mode");
      btn.dataset.themeState = t;
    }
    window.dispatchEvent(new CustomEvent("silmaril-theme-change", { detail: { theme: t } }));
  }

  function toggle() {
    const next = current.peek() === "dark" ? "light" : "dark";
    current.value = next;
    try { localStorage.setItem(STORAGE_KEY, next); } catch { /* ignore */ }
    applyTheme(next);
  }

  function isDark() {
    return current.peek() === "dark";
  }

  function cytoscapePalette() {
    return isDark()
      ? {
          nodeBg: "#16161a",
          nodeFg: "#f4f4f5",
          nodeBorder: "#3f3f46",
          groupBg: "#1e1e24",
          groupBorder: "#6366f1",
          stackBg: "#18181c",
          stackBorder: "#52525b",
          stackUnderlay: "#27272a",
          badBg: "#3b1219",
          badBorder: "#f43f5e",
          badFg: "#fda4af",
          depFg: "#71717a",
          depBg: "#141417",
          edgeLine: "#71717a",
          edgeLabelBg: "#09090b",
          regionBg: "#141418",
          regionBorder: "#27272a",
          regionFg: "#a1a1aa",
          rootBorder: "#fafafa",
          focusUnderlay: "#6366f1",
        }
      : {
          nodeBg: "#ffffff",
          nodeFg: "#18181b",
          nodeBorder: "#71717a",
          groupBg: "#f4f4f5",
          groupBorder: "#4f46e5",
          stackBg: "#f4f4f5",
          stackBorder: "#a1a1aa",
          stackUnderlay: "#d4d4d8",
          badBg: "#ffe4e6",
          badBorder: "#e11d48",
          badFg: "#9f1239",
          depFg: "#71717a",
          depBg: "#f4f4f5",
          edgeLine: "#71717a",
          edgeLabelBg: "#fafafa",
          regionBg: "#f4f4f5",
          regionBorder: "#d4d4d8",
          regionFg: "#52525b",
          rootBorder: "#111111",
          focusUnderlay: "#eab308",
        };
  }

  applyTheme(initial);
  return Object.freeze({ current, toggle, isDark, applyTheme, cytoscapePalette });
})();

// ---------- Cmd+K Command Palette & Interactive Shell Enhancements ----------
const ExploreCommandPalette = (() => {
  let modalEl = null;
  let inputEl = null;
  let listEl = null;
  let activeIdx = 0;
  let currentItems = [];

  function ensureModal() {
    if (modalEl) return modalEl;
    modalEl = document.createElement("div");
    modalEl.id = "cmdk-backdrop";
    modalEl.className = "cmdk-backdrop";
    modalEl.hidden = true;
    modalEl.setAttribute("role", "dialog");
    modalEl.setAttribute("aria-modal", "true");
    modalEl.setAttribute("aria-label", "Command palette");
    modalEl.innerHTML =
      '<div class="cmdk-dialog">' +
        '<div class="cmdk-header">' +
          '<span class="cmdk-icon" aria-hidden="true">⌘</span>' +
          '<input type="search" id="cmdk-input" class="cmdk-input" placeholder="Jump to any view, problem, SQL table, or action…" autocomplete="off" spellcheck="false" aria-label="Command palette search">' +
          '<kbd class="cmdk-esc">ESC</kbd>' +
        '</div>' +
        '<div id="cmdk-list" class="cmdk-list" role="listbox" aria-label="Suggestions"></div>' +
        '<div class="cmdk-footer">' +
          '<span><kbd>↑</kbd><kbd>↓</kbd> navigate</span>' +
          '<span><kbd>↵</kbd> open</span>' +
          '<span><kbd>esc</kbd> close</span>' +
        '</div>' +
      '</div>';
    document.body.appendChild(modalEl);
    inputEl = modalEl.querySelector("#cmdk-input");
    listEl = modalEl.querySelector("#cmdk-list");

    modalEl.addEventListener("click", (e) => {
      if (e.target === modalEl || e.target.classList.contains("cmdk-esc")) close();
    });
    inputEl.addEventListener("input", () => {
      activeIdx = 0;
      renderItems(inputEl.value.trim());
    });
    inputEl.addEventListener("keydown", (e) => {
      if (e.key === "ArrowDown") {
        e.preventDefault();
        if (currentItems.length) {
          activeIdx = (activeIdx + 1) % currentItems.length;
          highlightActive();
        }
      } else if (e.key === "ArrowUp") {
        e.preventDefault();
        if (currentItems.length) {
          activeIdx = (activeIdx - 1 + currentItems.length) % currentItems.length;
          highlightActive();
        }
      } else if (e.key === "Enter") {
        e.preventDefault();
        if (currentItems[activeIdx]) executeItem(currentItems[activeIdx]);
      } else if (e.key === "Escape") {
        e.preventDefault();
        close();
      }
    });
    listEl.addEventListener("click", (e) => {
      const row = e.target.closest("[data-cmdk-idx]");
      if (row) {
        const item = currentItems[Number(row.dataset.cmdkIdx)];
        if (item) executeItem(item);
      }
    });
    return modalEl;
  }

  function highlightActive() {
    if (!listEl) return;
    for (const el of listEl.querySelectorAll("[data-cmdk-idx]")) {
      const on = Number(el.dataset.cmdkIdx) === activeIdx;
      el.classList.toggle("is-active", on);
      el.setAttribute("aria-selected", String(on));
      if (on) el.scrollIntoView({ block: "nearest" });
    }
  }

  function executeItem(item) {
    close();
    if (item.action) item.action();
    else if (item.href) location.hash = item.href;
  }

  function buildCatalog(query) {
    const q = query.toLowerCase();
    const out = [];

    // 1. All registered views
    const viewItems = [];
    for (const v of VIEWS.values()) {
      if (typeof v.nav === "number" || ["docs", "statuses", "schema", "about", "logic-graph", "named-logic"].includes(v.id)) {
        viewItems.push({
          category: "View",
          title: v.title,
          subtitle: `#/${v.id}`,
          badge: "VIEW",
          href: `#/${v.id}`,
          search: `${v.title} ${v.id} view tab`.toLowerCase(),
        });
      }
    }
    for (const item of viewItems) {
      if (!q || item.search.includes(q)) out.push(item);
    }

    // 2. Quick Actions
    const actions = [
      {
        category: "Action",
        title: ExploreTheme.isDark() ? "Switch to Light Theme" : "Switch to Dark Obsidian Theme",
        subtitle: "Toggle color appearance",
        badge: "THEME",
        action: () => ExploreTheme.toggle(),
        search: "theme dark light mode appearance toggle",
      },
      {
        category: "Action",
        title: "Database Connection & VFS Stats",
        subtitle: source.label || "Inspect SQLite Range VFS & switch database",
        badge: "DB",
        action: () => sourceDialog(),
        search: "database sqlite vfs range stats source open file",
      },
      {
        category: "Action",
        title: "Silmaril Projects Help & Guide",
        subtitle: "Open documentation & status code guide",
        badge: "HELP",
        action: () => { if (typeof openHelpDialog === "function") openHelpDialog(); },
        search: "help guide documentation status codes szs",
      },
    ];
    for (const a of actions) {
      if (!q || a.search.includes(q)) out.push(a);
    }

    // 3. SQL Tables & Views from TABLE_DOCS
    if (typeof TABLE_DOCS === "object" && TABLE_DOCS) {
      for (const [tname, tdoc] of Object.entries(TABLE_DOCS)) {
        if (!tables.size || tables.has(tname)) {
          const s = `${tname} ${tdoc} table schema sql`.toLowerCase();
          if (!q ? out.length < 28 : s.includes(q)) {
            out.push({
              category: "Table",
              title: tname,
              subtitle: tdoc,
              badge: "SQL",
              href: `#/schema/${encodeURIComponent(tname)}`,
              search: s,
            });
          }
        }
      }
    }

    // 4. Problems from problemIndex (when loaded in memory)
    if (pindex && pindex.db === be && pindex.resolvedList) {
      let matchedProblems = 0;
      for (const e of pindex.resolvedList) {
        if (matchedProblems >= 25) break;
        if (!q && matchedProblems >= 8) break;
        if (!q || e.name.toLowerCase().includes(q)) {
          matchedProblems++;
          out.push({
            category: "Problem",
            title: e.name,
            subtitle: e.kind === "group" ? "Problem group" : `Status: ${e.st ? e.st.code : "OPN"}`,
            badge: e.st ? e.st.code : "PROB",
            href: `#/problem/${encodeURIComponent(e.name)}`,
            search: e.name.toLowerCase(),
          });
        }
      }
    }

    return out.slice(0, 45);
  }

  function renderItems(query) {
    currentItems = buildCatalog(query);
    if (!currentItems.length) {
      listEl.innerHTML = '<div class="cmdk-empty">No matching views, problems, or SQL tables.</div>';
      return;
    }
    listEl.innerHTML = currentItems.map((item, idx) =>
      `<div class="cmdk-item${idx === activeIdx ? " is-active" : ""}" role="option" aria-selected="${idx === activeIdx}" data-cmdk-idx="${idx}">` +
        `<div class="cmdk-item-main">` +
          `<span class="cmdk-item-title">${esc(item.title)}</span>` +
          `<span class="cmdk-item-sub">${esc(item.subtitle || "")}</span>` +
        `</div>` +
        `<span class="cmdk-badge cmdk-badge-${esc(item.category.toLowerCase())}">${esc(item.badge || item.category)}</span>` +
      `</div>`
    ).join("");
  }

  function open() {
    ensureModal();
    modalEl.hidden = false;
    inputEl.value = "";
    activeIdx = 0;
    renderItems("");
    if (tables.has("problems") && (!pindex || !pindex.resolvedList)) {
      problemIndex().then((idx) => {
        if (idx && idx.list) pindex.resolvedList = idx.list;
        if (!modalEl.hidden) renderItems(inputEl.value.trim());
      }).catch(() => {});
    }
    requestAnimationFrame(() => inputEl.focus());
  }

  function close() {
    if (!modalEl || modalEl.hidden) return;
    modalEl.hidden = true;
  }

  function toggle() {
    if (modalEl && !modalEl.hidden) close();
    else open();
  }

  return Object.freeze({ open, close, toggle });
})();

function wireReactiveShell() {
  // Theme toggle button in header
  const themeBtn = document.getElementById("theme-toggle");
  if (themeBtn) {
    ExploreTheme.applyTheme(ExploreTheme.current.peek());
    themeBtn.addEventListener("click", () => ExploreTheme.toggle());
  }

  // Command palette button in header
  const cmdkBtn = document.getElementById("cmd-k-btn");
  if (cmdkBtn) {
    cmdkBtn.addEventListener("click", () => ExploreCommandPalette.open());
  }

  // Global keyboard shortcuts: Cmd+K / Ctrl+K for Command Palette
  document.addEventListener("keydown", (e) => {
    if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === "k") {
      e.preventDefault();
      ExploreCommandPalette.toggle();
    }
  });

  // Collapsible sidebar groups (click on .nav-group > p toggles .is-collapsed) + hover-intent prefetch
  const nav = document.getElementById("nav");
  if (nav) {
    nav.addEventListener("click", (e) => {
      const groupTitle = e.target.closest(".nav-group > p");
      if (groupTitle) {
        const group = groupTitle.parentElement;
        const collapsed = group.classList.toggle("is-collapsed");
        groupTitle.setAttribute("aria-expanded", String(!collapsed));
      }
    });
    let hoverTimer = null;
    nav.addEventListener("mouseover", (e) => {
      const link = e.target.closest('a[href^="#/"]');
      if (!link) return;
      clearTimeout(hoverTimer);
      const viewId = (link.getAttribute("href") || "").replace(/^#\/?/, "").split("/")[0];
      hoverTimer = setTimeout(() => {
        ExploreQueryCache.prefetchView(viewId);
      }, 90);
    });
    nav.addEventListener("mouseout", () => clearTimeout(hoverTimer));
    nav.addEventListener("click", () => clearTimeout(hoverTimer), true);
  }
}
