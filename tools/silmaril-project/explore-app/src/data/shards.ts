// Precomputed data (explore-data/, written by `sil project explore`; explore_data.rs) for the one
// database file it describes. The shell reads the served file's first 100 bytes and its length
// (the same probe the runtime makes to open it) and uses the data only when both match; for any
// other file every view reads SQLite as before.
import { signal } from "@preact/signals";
import { DATA, DB_META, PARAMS, defaultDbUrl } from "../config";
import { S, type ProblemStatus, type StatusRow } from "../lib/status";

export interface DbObject { name: string; type: "table" | "view"; rows: number | null; columns: string[] }

export interface Bootstrap {
  format: string;
  db: { url: string; size: number; sha256: string; header: string };
  schema: string | null;
  objects: DbObject[];
  indexes: string[];
  projects: Record<string, unknown>[];
  meta: Record<string, unknown>[];
  names: Partial<Record<"value" | "format" | "machine" | "artifact", string[]>>;
  shards: { problems?: string; queries?: Record<string, string> };
}

export interface ProblemEntry {
  i: number;
  name: string;
  kind: string;
  arity: number | null;
  row: StatusRow;
  st: ProblemStatus;
  title: string | null;
  module: string | null;
  detached: number | null;
  tier: string | null;
  lower: string;
}

export interface ProblemIndex {
  list: ProblemEntry[];
  byName: Map<string, ProblemEntry>;
  tooLarge?: number;
}

const FORMAT = "silmaril.explore-data.v1";

/** The published collection manifest (`data/bootstrap.json`, explore_index.rs; DATA_CONTRACT.md):
 * which views have records and how many, for the page's own database. */
export interface Manifest {
  version: 1;
  buildId: string;
  dbSha256: string;
  dbSizeBytes: number;
  projectMeta: { name: string | null; corpusOnly: boolean };
  views: Record<string, { title: string; group: string; available: boolean; total: number }>;
}
export const manifest = signal<Manifest | null>(null);
/** The same rules as the runtime's loader (shards.js): http(s), the page's build, its database. */
export async function loadManifest(): Promise<void> {
  const build = DB_META?.buildId;
  if (!/^https?:$/.test(location.protocol) || !/^[0-9a-f]{64}$/.test(build || "") || PARAMS.has("db") || PARAMS.has("load")) return;
  const m = await fetchJson<Manifest>(`data/bootstrap.json?v=${build}`);
  if (m && m.version === 1 && m.buildId === build && m.dbSha256 === DB_META!.sha256 && m.dbSizeBytes === DB_META!.size &&
      m.views && typeof m.views === "object" && m.projectMeta) manifest.value = m;
}

/** "loading" until the probe and bootstrap.json are in; then whether the data applies. */
export const shardState = signal<"loading" | "valid" | "absent">("loading");
export const bootstrap = signal<Bootstrap | null>(null);
export const problemShard = signal<ProblemIndex | null>(null);
/** The database URL the data describes (absolute), when it applies. */
export let shardDbUrl: string | null = null;

async function fetchJson<T>(path: string): Promise<T | null> {
  try {
    const r = await fetch(path);
    return r.ok ? ((await r.json()) as T) : null;
  } catch {
    return null;
  }
}

function base64(bytes: Uint8Array): string {
  let s = "";
  for (const b of bytes) s += String.fromCharCode(b);
  return btoa(s);
}

/** The served file's length and first 100 bytes (base64), or null when the server does not
 * answer a Range request with exactly those bytes. Never reads more than the header. */
let shared: { url: string; response: Promise<Response> } | null = null;
/** The probe's response, once, for the runtime's first open of `url` (vfs-transport.js). */
export function takeProbe(url: string): Promise<Response> | null {
  if (!shared || shared.url !== url) return null;
  const r = shared.response;
  shared = null;
  return r;
}

async function probe(url: string): Promise<{ size: number; header: string } | null> {
  try {
    const response = fetch(url, { headers: { Range: "bytes=0-99" }, cache: "no-store" });
    shared = { url, response };
    // not taken (another database was opened): release its body
    setTimeout(() => { if (shared?.response === response) { shared = null; response.then((x) => x.body?.cancel()).catch(() => {}); } }, 20000);
    const r = (await response).clone();
    if (r.status !== 206) { r.body?.cancel().catch(() => {}); return null; }
    const m = /^bytes 0-99\/(\d+)$/.exec(r.headers.get("content-range") || "");
    const enc = r.headers.get("content-encoding");
    const body = new Uint8Array(await r.arrayBuffer());
    if (!m || (enc && enc !== "identity") || body.length !== 100) return null;
    return { size: Number(m[1]), header: base64(body) };
  } catch {
    return null;
  }
}

const preloaded = (file: string) => !!document.querySelector(`link[rel="preload"][href="${DATA}${file}"]`);

export async function loadShards(): Promise<void> {
  const url = defaultDbUrl();
  if (!url || location.protocol === "file:" || PARAMS.get("data") === "off" || !preloaded("bootstrap.json")) {
    shardState.value = "absent";
    return;
  }
  const problemsJson = preloaded("problems.json") ? fetchJson<RawProblems>(DATA + "problems.json") : Promise.resolve(null);
  const [boot, head] = await Promise.all([fetchJson<Bootstrap>(DATA + "bootstrap.json"), probe(url)]);
  const ok = !!boot && boot.format === FORMAT && new URL(boot.db.url, location.href).href === url &&
    !!head && head.size === boot.db.size && head.header === boot.db.header;
  if (!ok || !boot) {
    shardState.value = "absent";
    return;
  }
  shardDbUrl = url;
  bootstrap.value = boot;
  const raw = boot.shards.problems ? await problemsJson : null;
  if (raw && raw.format === "silmaril.explore-problems.v1") problemShard.value = decodeProblems(raw);
  shardState.value = "valid";
}

interface Dict { dict: string[]; idx: number[] }
interface RawProblems {
  format: string;
  n: number;
  names: [number, string][];
  kind: Dict; arity: (number | null)[]; expect: Dict; detached: (number | null)[];
  title: (string | null)[]; module: Dict; summary: Dict; verdict: Dict; tier: Dict;
  statusDict: string[]; established: number[][]; deprecated: Dict; finding: Dict;
  expectedOpen: [number, string | null, string | null][];
}

const at = (d: Dict, i: number) => (d.idx[i] < 0 ? null : d.dict[d.idx[i]]);

/** problems.json as the runtime's problem index (table.js `problemIndex`): the same rows, so the
 * same statuses. Problems with the same facts share one status object. */
export function decodeProblems(raw: RawProblems): ProblemIndex {
  const eo = new Map(raw.expectedOpen.map(([i, reason, note]) => [i, { reason: reason ?? "", note: note ?? null }]));
  const memo = new Map<string, ProblemStatus>();
  const list: ProblemEntry[] = new Array(raw.n);
  let prev = "";
  for (let i = 0; i < raw.n; i++) {
    const [k, rest] = raw.names[i];
    const name = (prev = prev.slice(0, k) + rest);
    const arity = raw.arity[i];
    const row: StatusRow = {
      summary: at(raw.summary, i) || "OPN",
      verdict: at(raw.verdict, i) || "unknown",
      expect: at(raw.expect, i),
      arity,
      established: raw.established[i].map((c) => raw.statusDict[c]),
      deprecated: at(raw.deprecated, i),
      finding: at(raw.finding, i),
      expectedOpen: eo.get(i) || null,
    };
    const key = `${row.summary}|${arity}|${row.expect}|${row.established}|${row.deprecated}|${row.finding}|${row.expectedOpen ? row.expectedOpen.reason + "\u0000" + row.expectedOpen.note : ""}`;
    let st = memo.get(key);
    if (!st) memo.set(key, (st = S.problemStatus(row)));
    const title = raw.title[i], module = at(raw.module, i);
    list[i] = {
      i, name, kind: at(raw.kind, i) || "prop", arity, row, st, title, module,
      detached: raw.detached[i], tier: at(raw.tier, i),
      lower: `${name}\u0000${title ?? ""}\u0000${module ?? ""}`.toLowerCase(),
    };
  }
  return { list, byName: new Map(list.map((e) => [e.name, e])) };
}

/** The recorded first-rendering queries of one route, when bootstrap.json lists them. */
export function routeQueryFile(key: string): string | null {
  const q = bootstrap.value?.shards.queries;
  return q && Object.hasOwn(q, key) ? DATA + q[key] : null;
}

export interface QueryEntry { kind: "query" | "exec"; sql: string; params: unknown[]; columns: string[]; rows: unknown[][] }

const loadedFiles = new Map<string, Promise<QueryEntry[]>>();
export function loadQueryFile(file: string): Promise<QueryEntry[]> {
  let p = loadedFiles.get(file);
  if (!p) {
    p = fetchJson<{ format: string; entries: QueryEntry[] }>(file).then((j) => (j && j.format === "silmaril.explore-queries.v1" ? j.entries : []));
    loadedFiles.set(file, p);
  }
  return p;
}
