// The route outlet: what #main shows. Native views (views/*.tsx) render into a Preact root inside
// #main; the runtime's views render HTML into #main itself (`renderView`). Either way the previous
// page stays until the next one is ready (no blank page), stale renderings are superseded, and
// `window.explore` says which view is current and whether it has settled (the browser tests and
// the performance test read it).
import { effect, signal } from "@preact/signals";
import { render, type ComponentType } from "preact";
import { xs } from "../env";
import { routeQueryFile, shardState } from "../data/shards";
import { addPrecomputed } from "../data/query";
import { legacy, loadGraphLibs, precomputedOpen, runtimeError } from "../data/runtime";
import { corpusOnly, NATIVE_IDS } from "../nav";
import { parseHash, route, silentChange, type Route } from "../router";
import { RouteSkeleton } from "../ui/skeleton";

export interface NativeProps {
  route: Route;
  /** The view has drawn everything it shows (the route has settled). */
  ready: (from?: "data" | "sql" | "cache") => void;
  /** The view has drawn its primary content; the rest follows (ready then settles the route). */
  paint: (from?: "data" | "sql" | "cache") => void;
  /** The view's first reading failed in a way the database open handles (a snapshot change). */
  fail: (e: unknown) => void;
}
export interface NativeView {
  id: string;
  component: ComponentType<NativeProps>;
  /** needs the open database */
  db?: boolean;
  /** whether it can draw this route (else the runtime's view of the same id does) */
  when?: (r: Route) => boolean;
}

const NATIVE = new Map<string, NativeView>();
export function registerNative(v: NativeView) { NATIVE.set(v.id, v); NATIVE_IDS.add(v.id); }

/** A route is loading (the top bar shows progress; the page dims after a moment). */
export const pending = signal(false);
/** The view and route on screen. */
export const shown = signal<{ id: string; hash: string } | null>(null);

const GRAPH_ROUTES = new Set(["graph", "machine", "logic-graph", "wasm-module", "wasm-func", "wasm-component", "elf-graph"]);
const NO_SCROLL_RESET = new Set(["graph"]);

let main: HTMLElement | undefined;
// A database (re)open mounts the views that read it afresh, so their first reading is of it.
let dbEpoch = 0;
const mountKey = (v: NativeView) => (v.db ? `${v.id}:${dbEpoch}` : v.id);
const nativeHost = document.createElement("div");
nativeHost.className = "view-root";
let nativeMounted = false;
let token = 0;
let last: { id: string; key: string } | null = null;
let started = 0;

function resolveId(r: Route): string {
  const l = legacy.value;
  if (corpusOnly.value) return r.id.startsWith("corpus") || r.id === "sql" ? r.id : "corpus";
  if (NATIVE.has(r.id) || l?.views.has(r.id)) return r.id;
  return l ? "summary" : r.id;
}

function unmountNative() {
  if (nativeMounted) { render(null, nativeHost); nativeMounted = false; }
}

// The route's primary content is on screen (recorded once per route; timings for the tests).
let paintedTok = -1;
function markPaint(id: string, from: "data" | "sql" | "cache", tok: number) {
  if (tok !== token || paintedTok === tok) return;
  paintedTok = tok;
  const s = xs();
  s.painted = { view: id, hash: location.hash, at: performance.now(), from };
  const t = performance.now() - started;
  const timings = ((s.app as { timings?: unknown[] })?.timings ?? []) as { hash: string; ms: number; from: string }[];
  timings.push({ hash: location.hash, ms: Math.round(t * 10) / 10, from });
  if (timings.length > 500) timings.shift();
  s.app = Object.assign((s.app as object) || {}, { timings });
}

function settle(id: string, from: "data" | "sql" | "cache", tok: number) {
  if (tok !== token || !main) return;
  markPaint(id, from, tok);
  const s = xs();
  s.busy = false;
  s.view = id;
  s.hash = location.hash;
  pending.value = false;
  shown.value = { id, hash: location.hash };
  main.removeAttribute("aria-busy");
  if (legacy.value?.backend()) void legacy.value.updateStats().catch(() => {});
}

function showNative(v: NativeView, r: Route, tok: number): Promise<void> {
  const l = legacy.value;
  if (l) l.beginRoute();
  if (!main!.contains(nativeHost)) main!.replaceChildren(nativeHost);
  let done = false;
  let resolveFirst!: () => void, rejectFirst!: (e: unknown) => void;
  const first = new Promise<void>((res, rej) => { resolveFirst = res; rejectFirst = rej; });
  first.catch(() => {});
  const ready = (from: "data" | "sql" | "cache" = "data") => {
    if (done || tok !== token) return;
    done = true;
    settle(v.id, from, tok);
    resolveFirst();
  };
  const fail = (e: unknown) => { if (!done && tok === token) rejectFirst(e); };
  const paint = (from: "data" | "sql" | "cache" = "data") => {
    markPaint(v.id, from, tok);
    if (tok === token) { pending.value = false; main!.removeAttribute("aria-busy"); }
  };
  const C = v.component;
  render(<C key={mountKey(v)} route={r} ready={ready} paint={paint} fail={fail} />, nativeHost);
  nativeMounted = true;
  return first;
}

async function showLegacy(id: string, r: Route, tok: number, initial: boolean) {
  const l = legacy.value;
  if (!l || !l.backend()) {
    // the runtime or the database is still opening: a skeleton, unless a page is on screen
    if (!shown.value && !runtimeError.value) {
      if (!main!.contains(nativeHost)) main!.replaceChildren(nativeHost);
      render(<RouteSkeleton />, nativeHost);
      nativeMounted = true;
    }
    return;
  }
  // resolveId names a registered view, or a native one (shown by the caller)
  const view = l.views.get(id);
  if (!view) return;
  const key = view.id + (r.arg ? "/" + r.arg : "");
  const waits: Promise<unknown>[] = [];
  if (precomputedOpen.value) {
    const file = routeQueryFile(key) || routeQueryFile(view.id);
    if (file) waits.push(addPrecomputed(file));
  }
  if (GRAPH_ROUTES.has(view.id)) waits.push(loadGraphLibs().catch(() => {}));
  if (waits.length) await Promise.all(waits);
  if (tok !== token) return;
  const before = performance.now();
  const res = await l.renderView(view, r.arg, {
    initial,
    // the runtime's page replaces whatever was there (a native view, detached, stays mounted
    // until the new page is in, so a snapshot change can put it back)
    commit() {},
  });
  if (tok !== token || res === "superseded") return;
  if (res !== "changed") unmountNative();
  settle(view.id, performance.now() - before < 30 ? "cache" : "sql", tok);
}

/** Show the current route. `force`: re-render even if it is on screen (a new database);
 * `initial`: the database's first rendering, whose failure the database open handles (thrown). */
export async function show(force = false, silent = false, initial = false) {
  if (!main) return;
  const r = route.value;
  const id = resolveId(r);
  const key = id + "\u0000" + r.rest;
  const candidate = NATIVE.get(id);
  const native = candidate && (!candidate.when || candidate.when(r)) ? candidate : undefined;
  const same = last && last.id === id && last.key === key;
  if (same && !force) { if (!xs().busy) xs().hash = location.hash; return; }
  const sameView = !!last && last.id === id;
  if (silent && sameView && !force) {
    // the view wrote its own state into the URL: it already shows it
    last = { id, key };
    if (!xs().busy) xs().hash = location.hash;
    if (native && nativeMounted && main.contains(nativeHost)) {
      const C = native.component;
      render(<C key={mountKey(native)} route={r} ready={() => {}} paint={() => {}} fail={() => {}} />, nativeHost);
    }
    return;
  }
  last = { id, key };
  const tok = ++token;
  started = performance.now();
  const s = xs();
  s.busy = true;
  s.view = id;
  pending.value = true;
  main.setAttribute("aria-busy", "true");
  if (!(sameView && native) && !NO_SCROLL_RESET.has(id)) window.scrollTo(0, 0);
  try {
    if (native) {
      if (native.db && !legacy.value?.backend()) {
        // keep the skeleton; dbVersion re-runs this route once the database is open
        if (!main.contains(nativeHost)) main.replaceChildren(nativeHost);
        render(<RouteSkeleton />, nativeHost);
        nativeMounted = true;
        last = null;
        return;
      }
      const first = showNative(native, r, tok);
      if (initial && native.db) await first;
    } else await showLegacy(id, r, tok, initial);
  } catch (e) {
    if (initial) throw e;
    if (tok === token) { s.busy = false; pending.value = false; console.error(e); }
  }
  if (tok === token && !native && !legacy.value?.backend()) last = null;
}

export function startOutlet(el: HTMLElement) {
  main = el;
  // a hash change or the runtime loading; a database opening calls `reroute` (the runtime's route())
  effect(() => {
    route.value;
    legacy.value;
    shardState.value;
    void show(false, silentChange);
  });
}

/** The runtime opened a database (`useDb` calls `route(true)`) or re-renders: draw the route on it. */
export function reroute(initial = false): Promise<void> {
  last = null;
  dbEpoch++;
  return show(true, false, initial);
}

export const currentRoute = () => parseHash(location.hash);
