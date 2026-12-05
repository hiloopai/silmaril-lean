// Data for native views: synchronous from explore-data/ when it applies, otherwise from SQLite,
// with the previous result kept on screen while the next one loads (no blank tables) and only the
// latest request allowed to land.
import { computed } from "@preact/signals";
import { useEffect, useRef, useState } from "preact/hooks";
import { dbVersion, legacy, precomputedOpen } from "./runtime";
import { problemShard, shardState, type ProblemEntry, type ProblemIndex } from "./shards";
import { S } from "../lib/status";

/** Whether explore-data/ describes what the page shows: before any database is open (the probe
 * matched the default database) or while that database is the open one. */
export const shardApplies = computed(() => {
  dbVersion.value;
  if (shardState.value !== "valid") return false;
  const open = legacy.value?.backend();
  return !open || precomputedOpen.value;
});

export interface Async<T> { data: T | undefined; error: unknown; loading: boolean; stale: boolean }

const memo = new Map<string, unknown>();
let memoDb = -1;

/** Run `fn` for `key` (null: nothing to run). The result is kept per open database and key. */
export function useAsync<T>(key: string | null, fn: (live: () => boolean) => Promise<T>): Async<T> {
  const db = dbVersion.value;
  if (memoDb !== db) { memo.clear(); memoDb = db; }
  const full = key == null ? null : `${db}\u0000${key}`;
  const known = full != null && memo.has(full);
  const [state, setState] = useState<{ key: string | null; data: T | undefined; error: unknown }>(() =>
    ({ key: known ? full : null, data: known ? (memo.get(full!) as T) : undefined, error: null }));
  const seq = useRef(0);
  useEffect(() => {
    if (full == null || known) return;
    const mine = ++seq.current;
    const live = () => mine === seq.current;
    fn(live).then((data) => {
      memo.set(full, data);
      if (live()) setState({ key: full, data, error: null });
    }, (error) => {
      if (live() && !(error && (error.name === "Superseded"))) setState((s) => ({ key: full, data: s.data, error }));
    });
    return () => { if (seq.current === mine) seq.current++; };
  }, [full]);
  if (known) return { data: memo.get(full!) as T, error: null, loading: false, stale: false };
  return { data: state.data, error: state.key === full ? state.error : null, loading: full != null, stale: state.data !== undefined };
}

/** The problem index: explore-data/problems.json, or the runtime's index read from SQLite. */
export function useProblemIndex(): Async<ProblemIndex> {
  const shard = shardApplies.value ? problemShard.value : null;
  const l = legacy.value;
  const none = !shard && !!l?.backend() && !l.tables().has("problems");
  const r = useAsync<ProblemIndex>(shard || none || !l?.backend() ? null : "problem-index", async () => {
    const idx = await l!.problemIndex();
    if (idx.tooLarge) return { list: [], byName: new Map(), tooLarge: idx.tooLarge };
    return { list: idx.list as ProblemEntry[], byName: idx.byName as Map<string, ProblemEntry> };
  });
  if (shard) return { data: shard, error: null, loading: false, stale: false };
  if (none) return { data: EMPTY, error: null, loading: false, stale: false };
  return r;
}

/** Titles of some problems (from the index entries when they carry them, else SQLite). */
export async function titlesOf(entries: ProblemEntry[]): Promise<Map<string, string | null>> {
  if (!entries.length || entries[0].title !== undefined) return new Map(entries.map((e) => [e.name, e.title ?? null]));
  const l = legacy.value;
  return l ? l.problemTitles(entries.map((e) => e.name)) : new Map();
}

const EMPTY: ProblemIndex = { list: [], byName: new Map() };

/** What a native view shows when its data could not be read. */
export function errorText(e: unknown): string {
  return String((e as Error)?.message || e);
}

export const DISPLAY = () => S.DISPLAY_ORDER.filter((c) => c !== "CON");
