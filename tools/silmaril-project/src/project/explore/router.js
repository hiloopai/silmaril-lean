// ---------- views and routing ----------
// A view is one route, `#/<id>/<arg>`. Views register themselves (see `registerView`); the
// navigation is built from the registered views that have a `nav` position. A view's
// `render(arg, ctx)` returns its HTML, or `{ html, init, dispose }` when it wires up controls
// after rendering (`init`, awaited) or holds resources to release when the route changes
// (`dispose`), or a promise of either.
//
// `ctx` belongs to one rendering of one route over one database:
//   ctx.arg            the decoded rest of the route (`""` for none)
//   ctx.alive()        whether this rendering is still current (same route, same database)
//   ctx.q(sql, params) rows as objects; ctx.tq(table, sql, params) [] when `table` is missing;
//   ctx.first(n, sql, params) the first n rows and whether there are more;
//   ctx.exec(sql)      sql.js's [{columns, values}]
//   ctx.onDispose(fn)  run fn when the route changes or another database is opened
// Every query of a superseded rendering rejects with `Superseded` (ignored by the router), so a
// slow query of an old route or an old database never writes into the current page.
class Superseded extends Error { constructor() { super("superseded"); this.name = "Superseded"; } }
let routeTok = 0, disposers = [];
// A promise that rejects with `Superseded` once the route or the database has changed.
function guarded(tok, db, p) {
  const live = () => tok === routeTok && db === be;
  return Promise.resolve(p).then((v) => { if (!live()) throw new Superseded(); return v; },
    (e) => { throw live() ? e : new Superseded(); });
}
function q(sql, params) { return guarded(routeTok, be, be.query(sql, params || [])); }
function tq(t, sql, params) { return tables.has(t) ? q(sql, params) : Promise.resolve([]); }
function dbExec(sql) { return guarded(routeTok, be, be.exec(sql)); }
function routeCtx(tok, db, arg) {
  return Object.freeze({ arg, alive: () => tok === routeTok && db === be,
    q: (sql, params) => guarded(tok, db, db.query(sql, params || [])),
    tq: (t, sql, params) => tables.has(t) ? guarded(tok, db, db.query(sql, params || [])) : Promise.resolve([]),
    first: async (n, sql, params) => { const rows = await guarded(tok, db, db.query(sql + " LIMIT " + (n + 1), params || [])); return { rows: rows.slice(0, n), more: rows.length > n }; },
    exec: (sql) => guarded(tok, db, db.exec(sql)),
    onDispose: (fn) => { if (tok === routeTok) disposers.push(fn); } });
}
function disposeRoute() {
  const ds = disposers; disposers = [];
  for (const d of ds) try { d(); } catch (e) { /* a view's cleanup must not stop the next one */ }
}
// The app shell (explore-app; explore.rs writes it next to the page) owns the hash router: it
// renders its native views itself and calls `renderView` for the views registered here, so the
// navigation, the route state (`window.explore`) and the transitions are the same for both.
// `route(initial)` re-renders the current route on the open database; `initial` is its first
// rendering (db.js `useDb`), whose snapshot change reopens the database instead of keeping the
// page. `beginRoute()` starts a new route: the previous one's queries reject with `Superseded`.
function beginRoute() { disposeRoute(); return ++routeTok; }
function route(initial = false) {
  if (!be || (!initial && !window.explore.ready)) return Promise.resolve();
  return window.ExploreApp ? window.ExploreApp.route(initial) : Promise.resolve();
}
// Render `view` for `arg` into #main. `hooks.commit()` runs just before the view's HTML replaces
// the current page (the shell keeps the previous page until then: no blank page while loading);
// `hooks.initial` is the database's first rendering. A snapshot change keeps the page that was
// there (the shell shows the update banner), except on the first rendering, where it is thrown.
// Resolves to "done", "changed", "superseded" or "error".
async function renderView(view, arg, hooks) {
  const db = be, main = $("#main");
  if (db.changed?.()) return "changed";
  const tok = beginRoute();
  const live = () => tok === routeTok;
  let previous;
  try {
    let r = await view.render(arg, routeCtx(tok, db, arg));
    if (!live()) return "superseded";
    if (typeof r === "string") r = { html: r };
    previous = [...main.childNodes];
    hooks.commit();
    main.innerHTML = r.html;
    if (r.dispose) disposers.push(r.dispose);
    if (r.init) await r.init();
    if (db.changed?.()) throw db.changed();
    return live() ? "done" : "superseded";
  } catch (e) {
    if (!live() || e instanceof Superseded) return "superseded";
    if (e instanceof SourceChanged) {
      if (hooks.initial) throw e;
      if (previous) main.replaceChildren(...previous);
      noteChanged(e);
      return "changed";
    }
    hooks.commit();
    main.innerHTML = `<p class="err">${esc(e.stack || e.message || e)}</p>`;
    return "error";
  } finally {
    if (live() && !db.changed?.()) await updateStats(db, tok);
  }
}
// Warm the caches a view's first rendering reads (queries and the view's own fetches) without
// showing it: the shell calls this when a link is hovered or the page is idle. The rendering is
// dropped; a newer route supersedes it like any other.
async function prefetchView(view, arg) {
  const tok = routeTok;
  try { await view.render(arg, routeCtx(tok, be, arg)); return true; }
  catch { return false; }
}
// Event handlers of a superseded route may still be awaiting a query: their rejection is expected.
window.addEventListener("unhandledrejection", (e) => { if (e.reason instanceof Superseded) e.preventDefault(); });


// ---------- sections: content other tasks add to existing pages ----------
// A section adds a block to the pages of one or more subjects, without editing their views:
//   registerSection({ id, title, on: ["artifact", "wasm-component", "wasm-module"], order,
//                     render(subject, ctx) -> HTML | "" | Promise })
// `subject` describes what the page shows (see `SECTION_SUBJECTS`); "" (or nothing) leaves the
// page as it is. A section that throws shows its error in its own block; the page still renders.
// Sections render in `order`, then by id, after the page's identity block (name, source, files).
const SECTION_SUBJECTS = {
  artifact: "{ kind: 'artifact', cid, sid, name, type, sha256, size }",
  "wasm-component": "{ kind: 'wasm-component', slug, title, cid, cidVia, sha256, name, path } (the registered blob; cid null for an embedded one; " +
    "cidVia 'sha256' when a Lean-built module's SHA-256 is exactly that of one registered artifact)",
  "wasm-module": "{ kind: 'wasm-module', slug, title, cid, cidVia, sha256, name, path } (as for components)",
};
const SECTIONS = [];
function registerSection(sec) {
  if (!sec || !/^[a-z][a-z0-9-]*$/.test(sec.id || "") || typeof sec.render !== "function") throw new Error("registerSection: needs an id and render");
  const on = [].concat(sec.on || []);
  if (!on.length || on.some((k) => !SECTION_SUBJECTS[k])) throw new Error(`registerSection: on must be among ${Object.keys(SECTION_SUBJECTS).join(", ")}`);
  if (SECTIONS.some((s) => s.id === sec.id)) throw new Error(`registerSection: ${sec.id} is registered twice`);
  SECTIONS.push(Object.freeze({ id: sec.id, title: sec.title || sec.id, on, order: sec.order || 0, render: sec.render }));
  SECTIONS.sort((a, b) => a.order - b.order || a.id.localeCompare(b.id));
}
async function sections(kind, subject, ctx) {
  let h = "";
  for (const sec of SECTIONS.filter((s) => s.on.includes(kind))) {
    let body;
    try { body = await sec.render(Object.freeze(Object.assign({ kind }, subject)), ctx); }
    catch (e) {
      if (e instanceof Superseded || e instanceof SourceChanged) throw e;
      body = `<p class="err">${esc(e.message || e)}</p>`;
    }
    if (body) h += `<section class="ext" data-section="${esc(sec.id)}"><h2>${esc(sec.title)}</h2>${body}</section>`;
  }
  return h;
}

// ---------- the API for views ----------
// `Explorer` is what a view file (explore/views/*.js, bundled after this file by explore.rs) may
// use: views register with `Explorer.registerView` (the contract is above), and `Explorer.ui`
// holds the shared components (ui.js, table.js). Everything else in this script is internal.
window.Explorer = Object.freeze({
  registerView,
  registerViewer,
  registerSection,
  ui: Object.freeze({ esc, href, link, badge, statusBadge, statusInfo, statusCode, statusText, expectationSummary, semantics: StatusSemantics, axiomChip, table, tableOf, dl, dialog, viewer, highlightWat, hexDump }),
  tables: () => new Set(tables),
  schema: SCHEMA,
});
