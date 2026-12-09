// Every query of the page goes through here (the runtime's db.js wraps each opened backend with
// `wrapBackend`). Three things make views fast and keep them consistent:
//
// 1. Results are kept for the open snapshot (a lazily read database never changes under the page:
//    vfs.js pins one ETag and length), so a view, tab, filter or page seen before is answered from
//    memory. A statement that is not a plain read bypasses the cache and clears it.
// 2. For the database explore-data/ describes, the recorded first-rendering queries of the views
//    come precomputed (`addPrecomputed`), so a first visit needs no reads either.
// 3. SQLite runs in one worker, one statement at a time. Statements wait here in order, and one
//    whose route has been superseded before its turn is dropped instead of run: rapid navigation
//    and typing never pile up stale work in front of the current view.
import { signal } from "@preact/signals";
import type { Backend, ExecResult, Row } from "../env";
import { loadQueryFile, type QueryEntry } from "./shards";

export class Superseded extends Error {
  constructor() { super("superseded"); this.name = "Superseded"; }
}

type Kind = "query" | "exec";
const keyOf = (kind: Kind, sql: string, params: unknown[]) => `${kind}\u0000${sql}\u0000${JSON.stringify(params)}`;
const READ = /^\s*(?:select|with|values|explain)\b|^\s*pragma\s+[\w.]+\s*(?:\(\s*'?[\w.]*'?\s*\))?\s*;?\s*$/i;

/** Counters for the page and the performance test (`window.explore.app.queries`). */
export const stats = { memory: 0, precomputed: 0, dispatched: 0, dropped: 0, errors: 0, ms: 0 };
export const activity = signal(0);

interface Task { run: () => Promise<unknown>; live: () => boolean; resolve: (v: unknown) => void; reject: (e: unknown) => void }

let open: { backend: Backend; memo: Map<string, Promise<unknown>>; pre: Map<string, unknown> | null } | null = null;
const queue: Task[] = [];
let running = false;
/** The route token of the runtime, read at enqueue and dispatch time (set by runtime.ts). */
export let routeToken: () => number = () => 0;
export function setRouteToken(f: () => number) { routeToken = f; }

async function pump() {
  if (running) return;
  running = true;
  activity.value++;
  try {
    while (queue.length) {
      const t = queue.shift()!;
      if (!t.live()) { stats.dropped++; t.reject(new Superseded()); continue; }
      const t0 = performance.now();
      stats.dispatched++;
      try { t.resolve(await t.run()); }
      catch (e) { stats.errors++; t.reject(e); }
      finally { stats.ms += performance.now() - t0; }
    }
  } finally {
    running = false;
    activity.value++;
  }
}

function schedule<T>(run: () => Promise<T>, live: () => boolean): Promise<T> {
  return new Promise<T>((resolve, reject) => {
    queue.push({ run, live, resolve: resolve as (v: unknown) => void, reject });
    void pump();
  });
}

function rowsOf(entry: QueryEntry): unknown {
  const value = (v: unknown) => (v && typeof v === "object" && "$blob" in (v as object)
    ? Uint8Array.from(atob((v as { $blob: string }).$blob), (c) => c.charCodeAt(0)) : v);
  if (entry.kind === "exec") {
    return entry.rows.length ? [{ columns: entry.columns, values: entry.rows.map((r) => r.map(value)) }] : [];
  }
  return entry.rows.map((r) => Object.fromEntries(entry.columns.map((c, i) => [c, value(r[i])])));
}

// Results are shared: hand out copies, so a view sorting or annotating its rows cannot change
// what the next view gets.
function copy(kind: Kind, v: unknown): unknown {
  if (kind === "query") return (v as Row[]).map((r) => ({ ...r }));
  return (v as ExecResult).map((r) => ({ columns: r.columns.slice(), values: r.values.map((x) => x.slice()) }));
}

/** Statements seen while recording (tests/explore/record-hot-queries.mjs builds
 * explore/hot-queries.json from them). */
let recording: { kind: Kind; sql: string; params: unknown[] }[] | null = null;
export function record(on: boolean) { recording = on ? [] : null; }
export function recorded() { return recording ? recording.slice() : []; }

function cached(kind: Kind, sql: string, params: unknown[], run: () => Promise<unknown>, live: () => boolean): Promise<unknown> {
  const o = open!;
  if (recording && READ.test(sql)) recording.push({ kind, sql, params });
  if (!READ.test(sql)) {
    o.memo.clear();
    return schedule(run, live);
  }
  const key = keyOf(kind, sql, params);
  const hit = o.memo.get(key);
  if (hit) {
    stats.memory++;
    // An in-flight statement of a superseded route is dropped: a caller that is still live runs it.
    return hit.then((v) => copy(kind, v), (e) => (e instanceof Superseded && live() && open === o
      ? cached(kind, sql, params, run, live) : Promise.reject(e)));
  }
  if (o.pre && o.pre.has(key)) {
    stats.precomputed++;
    const v = o.pre.get(key);
    o.memo.set(key, Promise.resolve(v));
    return Promise.resolve(copy(kind, v));
  }
  const p = schedule(run, live);
  o.memo.set(key, p);
  // failures (and dropped statements) are not remembered
  p.catch(() => { if (o.memo.get(key) === p) o.memo.delete(key); });
  return p.then((v) => copy(kind, v));
}

/** Wrap a backend the runtime opened. `precomputed`: whether explore-data/ describes it. */
export function wrapBackend(b: Backend, precomputed: boolean): Backend {
  open = { backend: b, memo: new Map(), pre: precomputed ? new Map() : null };
  queue.length = 0;
  const w = Object.create(b) as Backend;
  w.query = (sql, params) => {
    const tok = routeToken(), ps = params || [];
    return cached("query", sql, ps, () => b.query(sql, ps), () => routeToken() === tok) as Promise<Row[]>;
  };
  w.exec = (sql) => {
    const tok = routeToken();
    return cached("exec", sql, [], () => b.exec(sql), () => routeToken() === tok) as Promise<ExecResult>;
  };
  return w;
}

/** A query from a native view: `live()` says whether its result is still wanted. */
export function query(sql: string, params: unknown[] = [], live: () => boolean = () => true): Promise<Row[]> {
  if (!open) return Promise.reject(new Error("no database is open"));
  const b = open.backend;
  return cached("query", sql, params, () => b.query(sql, params), live) as Promise<Row[]>;
}
export function exec(sql: string, live: () => boolean = () => true): Promise<ExecResult> {
  if (!open) return Promise.reject(new Error("no database is open"));
  const b = open.backend;
  return cached("exec", sql, [], () => b.exec(sql), live) as Promise<ExecResult>;
}

/** Whether a statement's result is already known (memory or precomputed). */
export function isCached(kind: Kind, sql: string, params: unknown[] = []): boolean {
  const key = keyOf(kind, sql, params);
  return !!open && (open.memo.has(key) || !!open.pre?.has(key));
}

/** Add one precomputed file (explore-data/q/…) to the open snapshot's results. */
export async function addPrecomputed(file: string): Promise<void> {
  const o = open;
  if (!o || !o.pre) return;
  const entries = await loadQueryFile(file);
  if (open !== o) return;
  for (const e of entries) {
    const key = keyOf(e.kind, e.sql, e.params);
    if (!o.pre.has(key)) o.pre.set(key, rowsOf(e));
  }
}

export const hasOpen = () => !!open;
