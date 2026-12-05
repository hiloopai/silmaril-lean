// Prefetching: a link that is hovered or focused, or the hot views once the page is idle, get their
// data ready before they are opened, so opening them is a render from memory.
//
// - precomputed results (explore-data/q/…) are static files: always safe to fetch;
// - the runtime's views in SAFE render without side effects (their rendering only reads), so a
//   background rendering warms the query cache and their own file caches; it runs only while
//   nothing else is loading and is superseded by any navigation.
import { effect } from "@preact/signals";
import { addPrecomputed } from "../data/query";
import { legacy, loadGraphLibs, precomputedOpen } from "../data/runtime";
import { routeQueryFile, bootstrap } from "../data/shards";
import { navGroups } from "../nav";
import { parseHash } from "../router";
import { pending, shown } from "./outlet";

const SAFE = new Set([
  "problem", "value", "format", "artifact", "machine", "formal", "formal-row", "formal-problem", "formal-property", "presentation",
  "derivation-system", "derivation", "logics", "logic-table", "logic-coverage", "systems", "system", "interpretations",
  "languages", "language", "corpus", "corpus-artifact", "ir", "containers", "container", "component-tests", "compiler",
  "c-artifacts", "c-artifact", "elf", "elf-file", "wasm", "wasm-module", "wasm-component", "wast", "machines", "progress",
  "statuses", "schema", "about",
]);

const done = new Set<string>();
let running: Promise<unknown> | null = null;

function key(id: string, arg: string) { return id + (arg ? "/" + arg : ""); }

async function warm(href: string): Promise<void> {
  const r = parseHash(href);
  const l = legacy.value;
  const k = key(r.id, r.arg);
  if (done.has(k)) return;
  done.add(k);
  if (precomputedOpen.value) {
    const file = routeQueryFile(k) || (r.arg ? null : routeQueryFile(r.id));
    if (file) { await addPrecomputed(file); return; }
  }
  if (!l || !l.backend() || !SAFE.has(r.id)) return;
  const view = l.views.get(r.id);
  if (!view) return;
  if (view.id === "machine" || view.id.startsWith("wasm-")) void loadGraphLibs().catch(() => {});
  await l.prefetchView(view, r.arg);
}

/** Warm one in-app link, unless the page is busy (the current route always goes first). */
export function prefetchHref(href: string) {
  if (!/^#\//.test(href) || pending.value || running) return;
  const cur = shown.value;
  if (cur && cur.hash === href) return;
  running = warm(href).catch(() => {}).finally(() => { running = null; });
}

export function startPrefetch() {
  let timer = 0;
  let target: string | null = null;
  const intent = (a: Element | null, delay: number) => {
    const href = a?.getAttribute("href");
    if (!href || !href.startsWith("#/")) return;
    if (target === href) return;
    target = href;
    clearTimeout(timer);
    timer = window.setTimeout(() => prefetchHref(href), delay);
  };
  document.addEventListener("pointerover", (e) => intent((e.target as Element).closest?.("a[href^='#/']"), 60), { passive: true });
  document.addEventListener("pointerout", (e) => {
    if ((e.target as Element).closest?.("a[href^='#/']")) { clearTimeout(timer); target = null; }
  }, { passive: true });
  document.addEventListener("focusin", (e) => intent((e.target as Element).closest?.("a[href^='#/']"), 0));
  document.addEventListener("touchstart", (e) => intent((e.target as Element).closest?.("a[href^='#/']"), 0), { passive: true });

  // once a page is on screen and the database is open: the listed views, one at a time, when idle
  let idleStarted = false;
  effect(() => {
    if (idleStarted || !shown.value || !legacy.value?.backend() || !bootstrap.value) return;
    idleStarted = true;
    const queue = navGroups.value.flatMap((g) => g.items.map((i) => `#/${i.id}`));
    // views that read small files next to the page: rendered in the background once, so their
    // own caches hold the files (WAST's 9 MB report waits for a pointer)
    const SIDECAR = ["#/elf", "#/wasm", "#/compiler", "#/c-artifacts", "#/containers", "#/component-tests"];
    // WAST's report is a 9 MB file: read ahead only on a fast connection that does not save data
    const conn = (navigator as Navigator & { connection?: { effectiveType?: string; saveData?: boolean } }).connection;
    if (conn && conn.effectiveType === "4g" && !conn.saveData) SIDECAR.push("#/wast");
    const idle = (f: () => void) => ("requestIdleCallback" in window ? requestIdleCallback(() => f(), { timeout: 2000 }) : setTimeout(f, 200));
    const next = () => {
      const href = queue.shift();
      if (!href) {
        const side = SIDECAR.shift();
        if (!side) return;
        if (pending.value || running) { SIDECAR.unshift(side); setTimeout(() => idle(next), 300); return; }
        if (navGroups.value.some((g) => g.items.some((i) => `#/${i.id}` === side))) prefetchHref(side);
        setTimeout(() => idle(next), 50);
        return;
      }
      if (pending.value || running) { setTimeout(() => idle(next), 300); queue.unshift(href); return; }
      const r = parseHash(href);
      // idle time fetches precomputed files only; rendering waits for a pointer
      const file = precomputedOpen.value ? routeQueryFile(r.id) : null;
      if (file && !done.has(r.id)) { done.add(r.id); running = addPrecomputed(file).catch(() => {}).finally(() => { running = null; }); }
      idle(next);
    };
    idle(next);
  });
}
