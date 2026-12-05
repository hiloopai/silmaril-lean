// The globals the shell shares with the view runtime (explore/*.js, written to
// explore-assets/legacy.js) and with the browser tests (`window.explore`).

export type Row = Record<string, unknown>;
export type ExecResult = { columns: string[]; values: unknown[][] }[];

/** An open database as the view runtime's db.js builds it (lazy, whole file or local file). */
export interface Backend {
  mode: string;
  size?: number;
  tag?: string;
  query(sql: string, params?: unknown[]): Promise<Row[]>;
  exec(sql: string): Promise<ExecResult>;
  stats(): Promise<{ totalBytes: number; totalFetchedBytes: number; totalRequests: number } | null>;
  changed?(): unknown;
  close?(): void;
}

/** A view registered by the view runtime (`Explorer.registerView`). */
export interface LegacyView {
  id: string;
  title: string;
  nav?: number;
  tab: string;
  render(arg: string, ctx: unknown): unknown;
}

export interface LegacyNavGroup {
  title: string;
  routes: string[];
  views: LegacyView[];
}

/** `window.ExploreLegacy`, set by explore/main.js once the view runtime has loaded. */
export interface Legacy {
  views: Map<string, LegacyView>;
  sections: unknown[];
  navGroups(): LegacyNavGroup[];
  corpusOnly(): boolean;
  tables(): Set<string>;
  backend(): Backend | null;
  source(): { label: string | null; mode: string | null; schema: string | null; problem: string | null };
  boot(): Promise<void>;
  openUrl(u: string, opts?: { whole?: boolean }): Promise<boolean>;
  openFile(f: File): Promise<boolean>;
  sourceDialog(): Promise<void>;
  helpDialog(): Promise<void>;
  beginRoute(): number;
  renderView(view: LegacyView, arg: string, hooks: { commit(): void; initial?: boolean }): Promise<"done" | "changed" | "superseded" | "error">;
  prefetchView(view: LegacyView, arg: string): Promise<boolean>;
  updateStats(): Promise<void>;
  problemIndex(): Promise<{ list: { name: string; kind: string; arity: number | null; row: import("./lib/status").StatusRow; st: import("./lib/status").ProblemStatus }[]; byName: Map<string, unknown>; tooLarge?: number }>;
  problemTitles(names: string[]): Promise<Map<string, string | null>>;
  /** The HTML of a problem's page below its head ("" when there is no such problem). */
  problemBody(name: string): Promise<string>;
  statusBadge(x: unknown, opts?: unknown): string;
  routeToken(): number;
  isSuperseded(e: unknown): boolean;
  isSourceChanged(e: unknown): boolean;
}

/** The page state the browser tests read. */
export interface ExploreState {
  ready?: boolean;
  busy?: boolean;
  view?: string;
  hash?: string;
  mode?: string | null;
  source?: string | null;
  opened?: number;
  failed?: string | null;
  changed?: unknown;
  stats?: unknown;
  /** The shell's own marks: when the current view first showed its content, and from where. */
  painted?: { view: string; hash: string; at: number; from: "data" | "sql" | "cache" };
  app?: unknown;
  [k: string]: unknown;
}

declare global {
  interface Window {
    explore: ExploreState;
    ExploreLegacy?: Legacy;
    ExploreApp?: unknown;
    Explorer?: unknown;
  }
}

// The runtime (core.js) assigns `window.explore` a fresh object when it loads; the shell's own
// fields (the route state it maintains) are kept across that assignment.
const state: ExploreState = {};
const OWN = ["busy", "view", "hash", "painted", "app"] as const;
Object.defineProperty(window, "explore", {
  configurable: true,
  get: () => state,
  set: (v: ExploreState) => {
    const keep = Object.fromEntries(OWN.filter((k) => state[k] !== undefined).map((k) => [k, state[k]]));
    Object.assign(state, v, keep);
  },
});
export const xs = (): ExploreState => state;
