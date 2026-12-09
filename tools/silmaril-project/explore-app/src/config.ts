// What `sil project explore` wrote into the page: the database URLs, what it knew about the
// default database, and the project's manifest data (explore.html).

function json<T>(id: string, fallback: T): T {
  const el = document.getElementById(id);
  if (!el) return fallback;
  try { return (JSON.parse(el.textContent || "null") ?? fallback) as T; } catch { return fallback; }
}

export interface ProjectMeta {
  name?: string | null;
  description?: string | null;
  help?: string | null;
  helpDoc?: string | null;
  docsIndex?: string | null;
  docsDirs?: string[];
  home?: { href: string; label: string };
  /** The GitHub repository and commit the page links sources to (`--source-url`, `--source-rev`). */
  sourceRepo?: string | null;
  sourceRev?: string | null;
}

export const PARAMS = new URLSearchParams(location.search);
export const DB_URLS: string[] = json<string[]>("db-urls", []);
export const DB_META = json<{ url: string; size: number; sha256: string; buildId?: string | null } | null>("db-meta", null);
export const PROJECT_META = json<ProjectMeta | null>("project-meta", null);
export const PAGE_TITLE = document.title;

/** The URL the page opens (the view runtime tries `?db=` first, then the generated URLs). */
export function defaultDbUrl(): string | null {
  const u = PARAMS.get("db") || DB_URLS[0];
  return u ? new URL(u, location.href).href : null;
}

/** Assets next to the page (explore.rs writes them; relative, so a sub-path deploy works). */
export const ASSETS = "explore-assets/";
export const DATA = "explore-data/";

export const SOURCE = PROJECT_META?.sourceRepo && PROJECT_META?.sourceRev ? { repo: PROJECT_META.sourceRepo, rev: PROJECT_META.sourceRev } : null;
