// The Silmaril Project Explorer shell. Order of work on a cold load, all in parallel where they can:
//   1. this script and app.css (the HTML preloads them with explore-data/bootstrap.json and
//      problems.json);
//   2. the database's 100-byte header (to check that explore-data/ describes it) — the first
//      view is drawn from explore-data/ as soon as both are in;
//   3. the view runtime (explore-assets/legacy.js) and the pinned sql.js / sql.js-httpvfs, which
//      open the database lazily over HTTP Range requests for everything else.
import "./styles/app.css";
import { render } from "preact";
import { xs } from "./env";
import { loadManifest, loadShards } from "./data/shards";
import { startRuntime } from "./data/runtime";
import { stats as queryStats } from "./data/query";
import { App } from "./shell/App";
import { Palette } from "./shell/Palette";
import { reroute } from "./shell/outlet";
import { startPrefetch } from "./shell/prefetch";
import "./views/Summary";
import "./views/Browse";
import "./views/Problems";
import "./views/LeanInstances";
import "./views/Statuses";
import "./views/Problem";
import "./views/Sql";

const t0 = performance.now();
xs().app = { start: t0, queries: queryStats, timings: [] };

void loadShards();
void loadManifest();
const root = document.getElementById("app")!;
root.textContent = "";
render(<App><Palette /></App>, root);
// The runtime re-renders through `route` (a database opened); a new navigation only redraws the sidebar.
startRuntime({ route: (initial) => reroute(initial), navChanged: () => {} });
startPrefetch();
