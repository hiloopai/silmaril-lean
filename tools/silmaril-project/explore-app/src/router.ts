// Hash routes, as before: `#/<view>/<arg>`, where the arg may end in `?key=value…` (the namespace
// browser's filters, a list's search). The route is a signal: views re-render from it, and
// filters write it back (`setQuery`), so Back/Forward and deep links restore the same state.
import { computed, signal } from "@preact/signals";

export interface Route {
  /** The hash as written. */
  hash: string;
  /** The view id (`summary` when the hash is empty). */
  id: string;
  /** The rest of the route, decoded as the runtime decodes it (query included). */
  arg: string;
  /** The rest of the route before `?`, decoded. */
  path: string;
  /** The rest of the route as written. */
  rest: string;
  query: URLSearchParams;
}

export function parseHash(h: string): Route {
  const raw = h.replace(/^#\/?/, "");
  const slash = raw.indexOf("/");
  let head = slash < 0 ? raw : raw.slice(0, slash);
  let rest = slash < 0 ? "" : raw.slice(slash + 1);
  // `#/browse?status=OPN` (no slash): the query belongs to the rest
  const hq = head.indexOf("?");
  if (hq >= 0) { rest = head.slice(hq) + rest; head = head.slice(0, hq); }
  let arg = rest;
  try { arg = decodeURIComponent(rest); } catch { /* keep it as written */ }
  const qi = rest.indexOf("?");
  let path = qi < 0 ? rest : rest.slice(0, qi);
  try { path = decodeURIComponent(path); } catch { /* keep it as written */ }
  return { hash: h, id: head || "summary", arg, path, rest, query: new URLSearchParams(qi < 0 ? "" : rest.slice(qi + 1)) };
}

export const hash = signal(location.hash);
/** Whether the latest change of `hash` came from `history.replaceState`: a page recording its own
 * state in the URL (a filter as it is typed, a selection), not a navigation to re-render. */
export let silentChange = false;
window.addEventListener("hashchange", () => { hash.value = location.hash; });
for (const k of ["replaceState", "pushState"] as const) {
  const orig = history[k].bind(history);
  history[k] = (state: unknown, title: string, url?: string | URL | null) => {
    orig(state, title, url);
    if (location.hash === hash.peek()) return;
    silentChange = k === "replaceState";
    try { hash.value = location.hash; } finally { silentChange = false; }
  };
}
export const route = computed(() => parseHash(hash.value));

export function navigate(to: string, opts: { replace?: boolean } = {}) {
  if (to === location.hash) return;
  if (opts.replace) history.replaceState(history.state, "", to);
  else location.hash = to;
}

/** The current route with its query replaced (empty values removed). Typing in a search box
 * replaces the history entry; other changes push one. */
export function setQuery(params: Record<string, string | string[] | null | undefined>, opts: { replace?: boolean; view?: string } = {}) {
  const r = route.value;
  if (opts.view && r.id !== opts.view) return;
  const q = new URLSearchParams(r.query);
  for (const [k, v] of Object.entries(params)) {
    const s = Array.isArray(v) ? v.join(",") : v;
    if (s == null || s === "") q.delete(k); else q.set(k, s);
  }
  const qs = q.toString();
  const base = r.rest.split("?")[0];
  navigate(`#/${r.id}${base || qs ? "/" + base : ""}${qs ? "?" + qs : ""}`, opts);
}

export const hrefFor = (id: string, arg = "") => `#/${id}${arg ? "/" + encodeURIComponent(arg) : ""}`;
