// Optional first-viewport data for the generated page's default source. The page's
// content fingerprint covers the SQLite snapshot, project metadata and packaged sidecars.
const ExplorerShards = (() => {
  const build = DB_META?.buildId;
  let enabled = /^https?:$/.test(location.protocol) && /^[0-9a-f]{64}$/.test(build || "") &&
    !PARAMS.has("db") && !PARAMS.has("load");
  let epoch = 0, manifest = null;
  const requests = new Map();
  function load(path, validate) {
    if (!enabled) return Promise.resolve(null);
    if (!requests.has(path)) {
      const request = fetch(`data/${path}.json?v=${build}`).then(async response => {
        if (!response.ok) throw new Error();
        const data = await response.json();
        if (!enabled || data?.version !== 1 || data.buildId !== build || !validate(data)) throw new Error();
        return data;
      }).catch(() => { requests.delete(path); return null; });
      requests.set(path, request);
    }
    return requests.get(path);
  }
  const bootstrap = () => load("bootstrap", b => {
    if (b.dbSha256 !== DB_META.sha256 || b.dbSizeBytes !== DB_META.size || !b.views ||
        !b.projectMeta || !Array.isArray(b.quickSearch) || !Array.isArray(b.summary?.statusGroups)) return false;
    // Preserve the same expectation, exclusion and vacuity semantics as the live Summary.
    const displayStatuses = {}, attention = {}, excluded = {};
    for (const g of b.summary.statusGroups) {
      const status = StatusSemantics.problemStatus({ ...g, arity: g.closed ? 0 : 1 });
      for (const [counts, key] of [[displayStatuses, status.code], [attention, status.attention.list],
                                   [excluded, status.attention.excluded]]) {
        if (key) counts[key] = (counts[key] || 0) + g.count;
      }
    }
    Object.assign(b.summary, { displayStatuses, attention, excluded });
    manifest = b;
    return true;
  });
  const view = id => /^[a-z][a-z0-9-]*$/.test(id) && VIEWS.has(id)
    ? load("views/" + id, v => v.id === id && Array.isArray(v.rows) &&
      v.rows.every(r => r && typeof r === "object" && !Array.isArray(r)) &&
      Number.isSafeInteger(v.total) && v.total >= v.rows.length)
    : Promise.resolve(null);
  function clear() { $("#main > [data-shard-view]")?.remove(); }
  function disable() { enabled = false; manifest = null; epoch++; clear(); requests.clear(); }
  function finish(token) { if (token === epoch) { epoch++; clear(); } }
  const targets = {
    browse: ["name","browse"], problems: ["name","problem"], artifacts: ["cid","artifact"],
    formats: ["name","format"], machines: ["name","machine"], values: ["name","value"],
    formal: ["name","formal-row"], systems: ["name","system"], languages: ["name","language"],
    containers: ["name","container"], corpus: ["id","corpus-artifact"], elf: ["slug","elf-file"],
    "c-artifacts": ["sha256","c-artifact"], docs: ["path","docs"], sql: ["name","schema"],
    schema: ["name","schema"], progress: ["family","problem"], graph: ["child","problem"],
  };
  // Keep the current shell usable during SQLite startup. The normal renderer replaces this
  // first viewport with its controls, active filters, charts and deep pagination.
  async function paint() {
    const token = ++epoch, hash = location.hash;
    clear();
    if (!enabled) return;
    const b = await bootstrap();
    if (!b || token !== epoch || hash !== location.hash) return;
    if ($("#nav").dataset.build !== build) renderNav();
    if (!/^(?:#\/?[a-z0-9-]*\/?)?$/.test(hash)) return;
    const requested = hash.replace(/^#\/?/, "").replace(/\/$/, "");
    const id = requested || (b.projectMeta.corpusOnly ? "corpus" : "summary");
    const entry = b.views[id];
    if (!entry?.available || (b.projectMeta.corpusOnly && !["corpus","sql"].includes(id))) return;
    const data = await view(id);
    if (!data || !data.rows.length || data.total !== entry.total || token !== epoch || hash !== location.hash) return;
    const keys = Object.keys(data.rows[0]);
    const [key, route] = targets[id] || [];
    const cell = (r,k) => key === k && r[k] != null
      ? link(route, String(r[k])) : esc(r[k] ?? "");
    const head = id === "summary" ? b.projectMeta.name || entry.title : entry.title;
    const body = data.rows.map(r => "<tr>" + keys.map(k => "<td>" + cell(r,k) + "</td>").join("") + "</tr>").join("");
    const panel = document.createElement("section");
    panel.dataset.shardView = id;
    panel.innerHTML = `<h2>${esc(head)}</h2>` +
      `<div class="tablebox"><table><thead><tr>${keys.map(k => "<th>" + esc(k) + "</th>").join("")}</tr></thead><tbody>${body}</tbody></table></div>`;
    $("#main").prepend(panel);
    for (const a of document.querySelectorAll("#nav a")) {
      a.classList.toggle("on", a.hash === "#/" + VIEWS.get(id)?.tab);
    }
    markNavigationLocation(VIEWS.get(id));
    return true;
  }
  return Object.freeze({ bootstrap, view, disable, finish, paint, get manifest() { return manifest; }, get token() { return epoch; } });
})();
window.ExplorerShards = ExplorerShards;

