// ⌘K / Ctrl+K / "/": jump to any view, problem, registry entry, table or document, or run an
// action. Problems come from explore-data/ (instant, all of them); without it, from an indexed
// prefix lookup in SQLite.
import { signal } from "@preact/signals";
import { useEffect, useLayoutEffect, useMemo, useRef, useState } from "preact/hooks";
import { PROJECT_META } from "../config";
import { legacy, tablesSig } from "../data/runtime";
import { query } from "../data/query";
import { bootstrap, problemShard } from "../data/shards";
import { copyText, hrefOf } from "../lib/format";
import { EXTRA, navGroups, type Icon as IconName } from "../nav";
import { navigate } from "../router";
import { StatusBadge } from "../ui/badge";
import { ArrowRight, Icon, Search } from "../ui/icons";
import { setThemeMode, themeMode } from "./theme";
import { prefetchHref } from "./prefetch";

export const paletteOpen = signal(false);
export function openPalette() { paletteOpen.value = true; }

interface Item {
  id: string;
  section: string;
  label: string;
  sub?: string;
  href?: string;
  icon?: IconName;
  run?: () => void;
  score: number;
  badge?: unknown;
}

const RECENT_KEY = "silmaril-explore-recent";
function recents(): { href: string; label: string; section: string }[] {
  try { return JSON.parse(localStorage.getItem(RECENT_KEY) || "[]"); } catch { return []; }
}
function remember(i: Item) {
  if (!i.href) return;
  const list = [{ href: i.href, label: i.label, section: i.section }, ...recents().filter((r) => r.href !== i.href)].slice(0, 8);
  try { localStorage.setItem(RECENT_KEY, JSON.stringify(list)); } catch { /* private mode */ }
}

/** How well `text` matches `q` (lowercase): 0 for no match. */
function score(text: string, q: string): number {
  const t = text.toLowerCase();
  if (!q) return 1;
  if (t === q) return 100;
  if (t.startsWith(q)) return 80 - Math.min(20, t.length / 10);
  const at = t.indexOf(q);
  if (at < 0) return 0;
  const boundary = /[._\-/ :]/.test(t[at - 1] || "");
  return (boundary ? 60 : 40) - Math.min(20, at / 4) - Math.min(10, t.length / 20);
}

function Highlight({ text, q }: { text: string; q: string }) {
  if (!q) return <>{text}</>;
  const at = text.toLowerCase().indexOf(q);
  if (at < 0) return <>{text}</>;
  return <>{text.slice(0, at)}<mark>{text.slice(at, at + q.length)}</mark>{text.slice(at + q.length)}</>;
}

/** The shortcuts, and the dialog while it is open (mounted fresh each time, so nothing typed
 * right after opening it can be reset). */
export function Palette() {
  const back = useRef<Element | null>(null);
  useEffect(() => {
    const onKey = (e: KeyboardEvent) => {
      const typing = e.target instanceof HTMLElement && (e.target.isContentEditable || /^(INPUT|TEXTAREA|SELECT)$/.test(e.target.tagName));
      if ((e.key === "k" || e.key === "K") && (e.metaKey || e.ctrlKey) && !e.altKey) {
        e.preventDefault();
        paletteOpen.value = !paletteOpen.value;
      } else if (e.key === "/" && !typing && !e.metaKey && !e.ctrlKey && !e.altKey && !document.querySelector("dialog[open]")) {
        e.preventDefault();
        paletteOpen.value = true;
      }
    };
    document.addEventListener("keydown", onKey);
    return () => document.removeEventListener("keydown", onKey);
  }, []);
  const open = paletteOpen.value;
  useEffect(() => {
    if (open) back.current = document.activeElement;
    else if (back.current instanceof HTMLElement && back.current.isConnected) back.current.focus();
  }, [open]);
  return open ? <PaletteDialog /> : null;
}

function PaletteDialog() {
  const open = true;
  const [q, setQ] = useState("");
  const [active, setActive] = useState(0);
  const [sqlHits, setSqlHits] = useState<Item[]>([]);
  const input = useRef<HTMLInputElement>(null);
  const list = useRef<HTMLDivElement>(null);
  useLayoutEffect(() => { input.current?.focus(); }, []);

  const needle = q.trim().toLowerCase();

  // problems from SQLite when explore-data/ is not available: an indexed prefix range
  useEffect(() => {
    if (!open || problemShard.value || needle.length < 2 || !tablesSig.value?.has("problems")) { setSqlHits([]); return; }
    let live = true;
    const t = setTimeout(() => {
      query("SELECT name, title FROM problems WHERE name >= ? AND name < ? ORDER BY name LIMIT 8", [needle, needle + "￿"], () => live)
        .then((rows) => { if (live) setSqlHits(rows.map((r) => ({ id: "p:" + r.name, section: "Problems", label: String(r.name), sub: (r.title as string) || "", href: hrefOf("problem", String(r.name)), icon: "list" as const, score: 50 }))); })
        .catch(() => {});
    }, 80);
    return () => { live = false; clearTimeout(t); };
  }, [open, needle]);

  const items = useMemo<Item[]>(() => {
    if (!open) return [];
    const out: Item[] = [];
    const add = (i: Item) => { if (i.score > 0) out.push(i); };
    // views
    for (const g of navGroups.value) for (const v of g.items) {
      add({ id: "v:" + v.id, section: "Views", label: v.title, sub: g.title + " · " + v.hint, href: `#/${v.id}`, icon: v.icon, score: Math.max(score(v.title, needle), score(v.hint, needle) * 0.5) + 15 });
    }
    for (const v of EXTRA) add({ id: "v:" + v.id, section: "Views", label: v.title, sub: v.hint, href: `#/${v.id}`, icon: v.icon, score: score(v.title, needle) + 10 });
    if (PROJECT_META?.docsIndex) add({ id: "v:docs", section: "Views", label: "Project documentation", sub: "Guides and diagrams, inline", href: `#/docs/${PROJECT_META.docsIndex}`, icon: "book", score: score("documentation docs guides", needle) + 10 });
    if (needle) {
      // problems: name prefix and substring, then titles
      const idx = problemShard.value;
      if (idx) {
        const hits: Item[] = [];
        for (const e of idx.list) {
          if (!e.lower.includes(needle)) continue;
          const s = Math.max(score(e.name, needle), e.title ? score(e.title, needle) * 0.6 : 0);
          if (s > 0) hits.push({ id: "p:" + e.name, section: e.kind === "group" ? "Groups" : "Problems", label: e.name, sub: e.title || "", href: hrefOf("problem", e.name), icon: "list", score: s, badge: e.row });
        }
        hits.sort((a, b) => b.score - a.score || a.label.length - b.label.length);
        out.push(...hits.slice(0, 12));
      } else out.push(...sqlHits);
      const names = bootstrap.value?.names || {};
      for (const [kind, route, icon, section] of [["value", "value", "value", "Values"], ["format", "format", "format", "Formats"], ["machine", "machine", "machine", "Machines"], ["artifact", "artifact", "file", "Artifacts"]] as const) {
        const hits = (names[kind] || []).map((n) => ({ n, s: score(n, needle) })).filter((h) => h.s > 0).sort((a, b) => b.s - a.s).slice(0, 5);
        for (const h of hits) add({ id: `${kind}:${h.n}`, section, label: h.n, href: hrefOf(route, h.n), icon, score: h.s - 5 });
      }
      const objs = bootstrap.value?.objects.map((o) => o.name) || [...(tablesSig.value || [])];
      const th = objs.map((n) => ({ n, s: score(n, needle) })).filter((h) => h.s > 0).sort((a, b) => b.s - a.s).slice(0, 5);
      for (const h of th) add({ id: "t:" + h.n, section: "Tables", label: h.n, sub: "schema and a query", href: `#/schema/${encodeURIComponent(h.n)}`, icon: "table", score: h.s - 10 });
    } else {
      for (const r of recents()) out.unshift({ id: "r:" + r.href, section: "Recent", label: r.label, sub: r.section, href: r.href, icon: "dot", score: 200 });
    }
    const actions: Item[] = [
      ...(["system", "light", "dark"] as const).filter((m) => m !== themeMode.value).map((m): Item => ({
        id: "a:theme-" + m, section: "Actions", label: m === "system" ? "Theme: follow the system" : `Theme: ${m}`, icon: "info",
        run: () => setThemeMode(m), score: score(`theme ${m} appearance mode`, needle),
      })),
      { id: "a:db", section: "Actions", label: "Open another database…", icon: "file", run: () => void legacy.value?.sourceDialog(), score: score("open database file url sqlite", needle) },
      { id: "a:link", section: "Actions", label: "Copy link to this page", icon: "dot", run: () => void copyText(location.href), score: score("copy link url share", needle) },
      { id: "a:help", section: "Actions", label: "Help", icon: "info", run: () => void legacy.value?.helpDialog(), score: score("help", needle) },
    ];
    for (const a of actions) if (!needle || a.score > 0) out.push({ ...a, score: needle ? a.score - 10 : 0 });
    const order = ["Recent", "Views", "Problems", "Groups", "Values", "Formats", "Machines", "Artifacts", "Tables", "Actions"];
    // with a query: best first (sections then appear in the order of their best item)
    if (needle) out.sort((a, b) => b.score - a.score);
    else out.sort((a, b) => order.indexOf(a.section) - order.indexOf(b.section));
    return out.slice(0, 60);
  }, [open, needle, sqlHits, problemShard.value, bootstrap.value, navGroups.value]);

  // group for display, keeping the ranking order of sections' best items
  const sections = useMemo(() => {
    const m = new Map<string, Item[]>();
    for (const i of items) { if (!m.has(i.section)) m.set(i.section, []); m.get(i.section)!.push(i); }
    return [...m.entries()];
  }, [items]);
  const flat = useMemo(() => sections.flatMap(([, l]) => l), [sections]);

  useEffect(() => { setActive(0); }, [needle]);
  useEffect(() => {
    const el = list.current?.querySelector(`[data-i="${active}"]`);
    el?.scrollIntoView({ block: "nearest" });
    const it = flat[active];
    if (it?.href) prefetchHref(it.href);
  }, [active, flat]);

  const choose = (i: Item | undefined) => {
    if (!i) return;
    paletteOpen.value = false;
    remember(i);
    if (i.run) i.run();
    else if (i.href) navigate(i.href);
  };
  let n = -1;
  return (
    <div class="palette-scrim" onMouseDown={(e) => { if (e.target === e.currentTarget) paletteOpen.value = false; }}>
      <div class="palette" id="palette" role="dialog" aria-modal="true" aria-label="Search and jump">
        <div class="palette-input">
          <Search size={16} />
          <input ref={input} value={q} placeholder="Search problems, views, values, tables…" aria-label="Search" role="combobox"
            aria-expanded="true" aria-controls="palette-list" aria-activedescendant={flat[active] ? `pi-${active}` : undefined}
            spellcheck={false} autocomplete="off"
            onInput={(e) => setQ((e.target as HTMLInputElement).value)}
            onKeyDown={(e) => {
              if (e.key === "ArrowDown") { e.preventDefault(); setActive((a) => Math.min(flat.length - 1, a + 1)); }
              else if (e.key === "ArrowUp") { e.preventDefault(); setActive((a) => Math.max(0, a - 1)); }
              else if (e.key === "Enter") { e.preventDefault(); choose(flat[active]); }
              else if (e.key === "Escape") { e.preventDefault(); paletteOpen.value = false; }
              else if (e.key === "Tab") { e.preventDefault(); }
            }} />
          <kbd>esc</kbd>
        </div>
        <div class="palette-list" id="palette-list" role="listbox" ref={list}>
          {!flat.length && <div class="palette-empty">No matches for “{q}”.</div>}
          {sections.map(([title, l]) => (
            <div class="palette-section" key={title} role="group" aria-label={title}>
              <div class="palette-section-title">{title}</div>
              {l.map((i) => {
                n++;
                const k = n;
                return (
                  <div key={i.id} id={`pi-${k}`} data-i={k} role="option" aria-selected={k === active} class={`palette-item${k === active ? " active" : ""}`}
                    onMouseMove={() => { if (active !== k) setActive(k); }} onClick={() => choose(i)}>
                    <Icon name={i.icon || "dot"} size={15} />
                    <span class="pi-main"><span class={`pi-label${i.section === "Problems" || i.section === "Groups" || i.section === "Tables" || i.section === "Artifacts" ? " mono" : ""}`}><Highlight text={i.label} q={needle} /></span>
                      {i.sub && <span class="pi-sub">{i.sub}</span>}</span>
                    {i.badge ? <StatusBadge row={i.badge as never} chip={false} /> : null}
                    <ArrowRight size={14} class="pi-go" />
                  </div>
                );
              })}
            </div>
          ))}
        </div>
        <div class="palette-foot"><span><kbd>↑</kbd><kbd>↓</kbd> move</span><span><kbd>↵</kbd> open</span><span><kbd>esc</kbd> close</span></div>
      </div>
    </div>
  );
}
