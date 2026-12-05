// ---------- the bridge to the app shell ----------
// explore.rs bundles this file last, after every view has registered itself. The app shell
// (explore-app, loaded first) owns the page: it routes, draws the navigation and the chrome, and
// renders its native views. This runtime opens the database (db.js, vfs*.js), keeps its state and
// renders the views registered here (`renderView`). `ExploreLegacy` is what the shell may call.
wireAxiomDetails();
window.ExploreLegacy = Object.freeze({
  views: VIEWS,
  sections: SECTIONS,
  navGroups: () => navigationGroups(),
  corpusOnly: () => corpusOnlyNavigation(),
  tables: () => tables,
  backend: () => be,
  source: () => source,
  boot: () => boot(),
  openUrl: (u, opts) => openSource(u, () => openUrl(u, opts)),
  openFile: (f) => openFile(f),
  sourceDialog: () => sourceDialog(),
  helpDialog: () => openHelpDialog(),
  beginRoute,
  routeToken: () => routeTok,
  renderView,
  prefetchView,
  updateStats,
  problemIndex: () => problemIndex(),
  problemBody: (name) => problemBodyOf(name),
  problemTitles: (names) => problemTitles(names),
  statusBadge,
  statusInfo,
  isSuperseded: (e) => e instanceof Superseded,
  isSourceChanged: (e) => e instanceof SourceChanged,
});
if (window.ExploreApp) window.ExploreApp.legacyReady(window.ExploreLegacy);
