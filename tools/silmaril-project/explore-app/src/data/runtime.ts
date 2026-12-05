// The view runtime (explore/*.js, written to explore-assets/legacy.js): loaded after the shell's
// first paint, with the pinned sql.js and sql.js-httpvfs it opens databases with. It calls back
// through `window.ExploreApp` (the hooks below), and the shell calls it through
// `window.ExploreLegacy` (explore/main.js).
import { signal } from "@preact/signals";
import { ASSETS, DATA, DB_META, PARAMS } from "../config";
import type { Backend, Legacy } from "../env";
import { xs } from "../env";
import { problemShard, shardDbUrl, shardState, bootstrap, takeProbe } from "./shards";
import { addPrecomputed, record, recorded, setRouteToken, stats, wrapBackend as wrap } from "./query";

export const legacy = signal<Legacy | null>(null);
/** Increments whenever a database is opened (the runtime's `useDb`). */
export const dbVersion = signal(0);
export const tablesSig = signal<Set<string> | null>(null);
/** Whether the open database is the one explore-data/ describes. */
export const precomputedOpen = signal(false);
/** Whether the open database is the page's own (DB_META; the manifest describes it). */
export const ownOpen = signal(true);
export const navVersion = signal(0);
export const runtimeError = signal<string | null>(null);
/** The open database changed on the server (the runtime's `noteChanged`): the banner offers it. */
export const sourceProblem = signal<string | null>(null);

// Pinned files (the hashes are the upstream release files'; explore/vendor/README.md).
const VENDOR = {
  httpvfs: ["vendor/sql.js-httpvfs/index.js", "sha384-5qk6GQWgVBG/l7V06WbohoowHyJEIsLh6E/83WVlhQDFH8EKMe1yAWpEmemrSUgn"],
  sqljs: ["vendor/sql.js/sql-wasm.js", "sha384-1fHJox8K973mCCD3PTAOc0ljrAGXD2VeK8zf+vNIdx55pWPULNlpxKMkU8bF4nUd"],
  cytoscape: ["vendor/cytoscape/cytoscape.min.js", "sha384-IWROdLKRsN1UuJywMlWl7/blXQ8GEooN2n7dzTxfEPd7ybYIKCUJ2Ol/1Gpf3YV4"],
  dagre: ["vendor/dagre/dagre.min.js", "sha384-2IH3T69EIKYC4c+RXZifZRvaH5SRUdacJW7j6HtE5rQbvLhKKdawxq6vpIzJ7j9M"],
  cytoscapeDagre: ["vendor/cytoscape-dagre/cytoscape-dagre.js", "sha384-u69h9ebXeSjlg6q/rb1zKTRAGu/h8deCl0409xpS/QJctMKnc4M9Fzkm01VOQdeF"],
} as const;

const scripts = new Map<string, Promise<void>>();
/** Load a classic script next to the page once. Integrity is checked over http(s); a page opened
 * from a file cannot check it (no CORS there), and loads the same local files. */
export function loadScript(path: string, integrity?: string): Promise<void> {
  let p = scripts.get(path);
  if (!p) {
    p = new Promise<void>((resolve, reject) => {
      const s = document.createElement("script");
      s.src = path;
      s.async = false;
      if (integrity && location.protocol !== "file:") s.integrity = integrity;
      s.onload = () => resolve();
      s.onerror = () => { scripts.delete(path); reject(new Error(`could not load ${path}`)); };
      document.head.appendChild(s);
    });
    scripts.set(path, p);
  }
  return p;
}
const vendor = (k: keyof typeof VENDOR) => loadScript(ASSETS + VENDOR[k][0], VENDOR[k][1]);

/** cytoscape, dagre and cytoscape-dagre, for the views that draw graphs (on demand). */
export function loadGraphLibs(): Promise<void> {
  return Promise.all([vendor("cytoscape"), vendor("dagre")]).then(() => vendor("cytoscapeDagre"));
}

async function sourceMeta(): Promise<void> {
  if (document.getElementById("source-meta")) return;
  let text = "null";
  if (location.protocol !== "file:") {
    try { const r = await fetch(DATA + "source-meta.json"); if (r.ok) text = await r.text(); } catch { /* no source links */ }
  }
  const el = document.createElement("script");
  el.type = "application/json";
  el.id = "source-meta";
  el.textContent = text.replace(/</g, "\\u003c");
  document.body.appendChild(el);
}

/** The whole-file sql.js WASM for a page opened from a file (fetch cannot read files there). */
function sqlJsWasm(): Promise<ArrayBuffer> {
  return loadScript(ASSETS + "vendor/sql.js/sql-wasm.wasm.js").then(() => {
    const b64 = (window as unknown as { __silmarilSqlJsWasm?: string }).__silmarilSqlJsWasm || "";
    return Uint8Array.from(atob(b64), (c) => c.charCodeAt(0)).buffer;
  });
}

export interface AppHooks {
  route(initial: boolean): Promise<void>;
  navChanged(): void;
}
/** A newer snapshot was published (db.js `showSnapshotUpdate`): "read" while the page reads the
 * one it opened, "open" when opening failed because of it. The banner offers a reload. */
export const snapshotNotice = signal<"read" | "open" | null>(null);

/** Install `window.ExploreApp` and load the runtime. */
export function startRuntime(hooks: AppHooks): void {
  let current: Backend | null = null;
  window.ExploreApp = Object.freeze({
    wrapBackend(b: Backend, label: string): Backend {
      const url = (() => { try { return new URL(label, location.href).href; } catch { return label; } })();
      // explore-data/ applies only to the probed URL, and only while the runtime reads it lazily
      // at the probed length (vfs.js then pins its ETag); a whole download is not checked here.
      const pre = shardState.value === "valid" && url === shardDbUrl && /^lazy/.test(b.mode) && b.size === bootstrap.value?.db.size;
      precomputedOpen.value = pre;
      ownOpen.value = label === DB_META?.url && b.size === DB_META?.size && !b.mode.includes("differs");
      current = wrap(b, pre);
      return current;
    },
    dbOpened(info: { label: string; tables: Set<string>; prefill: (kind: string, names: string[], statuses?: [string, unknown][]) => void }) {
      tablesSig.value = new Set(info.tables);
      sourceProblem.value = null;
      const s = xs();
      s.app = Object.assign((s.app as object) || {}, { precomputed: precomputedOpen.value });
      if (precomputedOpen.value) {
        const idx = problemShard.value;
        if (idx) info.prefill("problem", idx.list.map((e) => e.name), idx.list.map((e) => [e.name, e.row]));
        const names = bootstrap.value?.names || {};
        for (const kind of ["value", "format", "machine", "artifact"] as const) {
          const list = names[kind];
          if (list && info.tables.has({ value: "value_defs", format: "formats", machine: "machines", artifact: "artifacts" }[kind])) info.prefill(kind, list);
        }
      }
      dbVersion.value++;
    },
    navChanged: () => { navVersion.value++; hooks.navChanged(); },
    sourceChanged: (message: string) => { sourceProblem.value = message; },
    route: (initial = false) => hooks.route(initial),
    snapshotUpdate: (kind: "read" | "open" | null) => { snapshotNotice.value = kind; },
    legacyReady(bridge: Legacy) {
      setRouteToken(() => bridge.routeToken());
      legacy.value = bridge;
    },
    problemIndex: () => (precomputedOpen.value ? problemShard.value : null),
    problemTitles(names: string[]) {
      const idx = precomputedOpen.value ? problemShard.value : null;
      if (!idx) return null;
      return new Map(names.map((n) => [n, idx.byName.get(n)?.title ?? null]));
    },
    problemsMatching(text: string) {
      const idx = precomputedOpen.value ? problemShard.value : null;
      if (!idx) return null;
      const t = String(text).toLowerCase();
      return new Set(idx.list.filter((e) => e.lower.includes(t)).map((e) => e.name));
    },
    sqlJsWasm,
    addPrecomputed,
    takeProbe,
    // for tests: record the statements of a rendering, and the query counters
    record,
    recorded,
    queryStats: () => ({ ...stats }),
  });
  void (async () => {
    try {
      await Promise.all([vendor("httpvfs"), vendor("sqljs"), sourceMeta()]);
      await loadScript(ASSETS + "legacy.js");
      if (!legacy.value) throw new Error("the view runtime did not start");
      // the runtime's own reader of the published manifest (shards.js): its navigation rules and,
      // when SQLite cannot open, its static first views (db.js boot) use it
      const shards = (window as unknown as { ExplorerShards?: { bootstrap(): Promise<unknown> } }).ExplorerShards;
      if (shards) await shards.bootstrap().catch(() => null);
      if (PARAMS.get("boot") !== "off") await legacy.value.boot();
    } catch (e) {
      runtimeError.value = String((e as Error)?.message || e);
      xs().failed = runtimeError.value;
    }
  })();
}
