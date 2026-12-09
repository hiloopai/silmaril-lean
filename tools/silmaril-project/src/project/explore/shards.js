// The reader of data/ (DATA_CONTRACT.md): the manifest and the first-viewport collections that
// `sil project explore` publishes for the page's default source, for views that want them before
// SQLite opens. The page's content fingerprint covers the SQLite snapshot, project metadata and
// packaged sidecars. The shell reads the manifest itself (explore-app data/shards.ts).
const ExplorerShards = (() => {
  const build = DB_META?.buildId;
  let enabled = /^https?:$/.test(location.protocol) && /^[0-9a-f]{64}$/.test(build || "") &&
    !PARAMS.has("db") && !PARAMS.has("load");
  let manifest = null;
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
  function disable() { enabled = false; manifest = null; requests.clear(); }
  return Object.freeze({ bootstrap, view, disable, get manifest() { return manifest; } });
})();
window.ExplorerShards = ExplorerShards;

