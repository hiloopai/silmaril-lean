// The page chrome, as the Hiloop console lays it out: the grouped sidebar (autoresearch's mark and
// the project's name at its head; a drawer on narrow screens) and beside it the page's header bar
// (breadcrumbs, search, database, theme, help) over #main, whose content the outlet manages.
import { computed, signal } from "@preact/signals";
import { Component, type ComponentChildren } from "preact";
import { useEffect, useLayoutEffect, useRef, useState } from "preact/hooks";
import { PROJECT_META } from "../config";
import { legacy, runtimeError, snapshotNotice } from "../data/runtime";
import { bootstrap, problemShard } from "../data/shards";
import { num } from "../lib/format";
import { corpusOnly, groupOf, navGroups, pageManifest, tabOf, titleOf } from "../nav";
import { route } from "../router";
import { BrandMark } from "../ui/brand";
import { AlertTriangle, ArrowLeft, Check, ChevronDown, CircleHelp, Command, Icon, Menu, Monitor, Moon, RefreshCw, Search, Sun, X } from "../ui/icons";
import { openPalette } from "./Palette";
import { pending, startOutlet } from "./outlet";
import { setThemeMode, theme, themeMode, type ThemeMode } from "./theme";

/** An element the runtime owns (it sets its content): rendered once, never diffed again. */
class Foreign extends Component<{ tag: "button" | "span" | "h1" | "div"; id: string; class?: string; attrs?: Record<string, string>; text?: string }> {
  shouldComponentUpdate() { return false; }
  render() {
    const { tag: Tag, id, class: cls, attrs, text } = this.props;
    return <Tag id={id} class={cls} {...(attrs || {})}>{text}</Tag>;
  }
}

// ---------- sidebar ----------
export const drawerOpen = signal(false);
const COLLAPSE_KEY = "silmaril-explore-collapsed";
const collapsed = signal<Set<string>>(new Set((() => { try { return JSON.parse(localStorage.getItem(COLLAPSE_KEY) || "[]"); } catch { return []; } })()));
function toggleGroup(key: string) {
  const next = new Set(collapsed.value);
  if (next.has(key)) next.delete(key); else next.add(key);
  collapsed.value = next;
  try { localStorage.setItem(COLLAPSE_KEY, JSON.stringify([...next])); } catch { /* private mode */ }
}

/** Row counts beside the sidebar entries, from explore-data/ (no queries). */
const counts = computed<Record<string, number | null | undefined>>(() => {
  const man = pageManifest.value;
  // counts of records only (not the dashboard's metrics, the graph's edges or the families)
  const NO_COUNT = new Set(["summary", "progress", "graph", "browse", "sql", "docs", "schema"]);
  if (man) return Object.fromEntries(Object.entries(man.views).filter(([id]) => !NO_COUNT.has(id)).map(([id, v]) => [id, v.available ? v.total : null]));
  const b = bootstrap.value;
  if (!b) return {};
  const rows = new Map(b.objects.map((o) => [o.name, o.rows]));
  const idx = problemShard.value;
  return {
    problems: idx ? idx.list.length : rows.get("problems") ?? null,
    artifacts: rows.get("artifacts") ?? null, formats: rows.get("formats") ?? null, values: rows.get("value_defs") ?? null,
    machines: rows.get("machines") ?? null, languages: rows.get("languages") ?? null, systems: rows.get("consequence_systems") ?? null,
    logics: rows.get("institutions") ?? null, corpus: rows.get("corpus_artifacts") ?? null,
  };
});

function Sidebar() {
  const r = route.value;
  const tab = tabOf(r.id);
  const groups = navGroups.value;
  const open = drawerOpen.value;
  const c = counts.value;
  return (
    <aside class={`sidebar${open ? " open" : ""}`} aria-label="Views">
      <div class="sidebar-head"><Brand /></div>
      <nav id="nav" aria-label="Explorer views" data-expanded={open ? "" : undefined}
        onClick={(e) => {
          const a = (e.target as HTMLElement).closest("a");
          if (a && e.button === 0 && !e.metaKey && !e.ctrlKey && !e.shiftKey && !e.altKey && drawerOpen.value) {
            drawerOpen.value = false;
            document.getElementById("main")?.focus({ preventScroll: true });
          }
        }}>
        {groups.map((g) => {
          const isCollapsed = collapsed.value.has(g.key) && !g.items.some((i) => i.id === tab);
          return (
            <div class="nav-group" key={g.key}>
              <button type="button" class="nav-group-head" aria-expanded={!isCollapsed} onClick={() => toggleGroup(g.key)}>
                <span>{g.title}</span><ChevronDown size={13} class="chev" />
              </button>
              {!isCollapsed && (
                <ul>
                  {g.items.map((i) => {
                    const on = i.id === tab;
                    const n = c[i.id];
                    return (
                      <li key={i.id}>
                        <a href={`#/${i.id}`} class={on ? "on" : undefined} aria-current={on ? (r.id === i.id ? "page" : "true") : undefined} title={i.hint}>
                          <Icon name={i.icon} size={15} />{i.title}
                        </a>
                        {n != null && <span class="nav-count" aria-hidden="true">{n >= 10000 ? `${Math.round(n / 1000)}k` : num(n)}</span>}
                      </li>
                    );
                  })}
                </ul>
              )}
            </div>
          );
        })}
      </nav>
      <div class="sidebar-foot">
        <button type="button" class="kbd-hint" onClick={() => openPalette()}><Command size={12} /> K <span>to jump anywhere</span></button>
      </div>
    </aside>
  );
}

// ---------- breadcrumbs ----------
function Crumbs() {
  const r = route.value;
  const tab = tabOf(r.id);
  const g = groupOf(r.id);
  const parts: { label: string; href?: string; mono?: boolean }[] = [];
  // a list: its group and its name; a detail page: the list it belongs to and its own name
  if (g && !corpusOnly.value && !r.path) parts.push({ label: g.title });
  parts.push({ label: titleOf(tab), href: `#/${tab}` });
  if (r.id !== tab && !r.path) parts.push({ label: titleOf(r.id), href: `#/${r.id}` });
  if (r.path) {
    const p = r.path.length > 64 ? r.path.slice(0, 30) + "…" + r.path.slice(-30) : r.path;
    parts.push({ label: p, mono: true });
  }
  return (
    <nav class="crumbs-bar" aria-label="Breadcrumb">
      <ol>
        {parts.map((p, i) => (
          <li key={i} class={p.mono ? "mono" : undefined}>
            {i > 0 && <span class="sep" aria-hidden="true">/</span>}
            {p.href && i < parts.length - 1 ? <a href={p.href}>{p.label}</a> : <span aria-current={i === parts.length - 1 ? "page" : undefined} title={p.label}>{p.label}</span>}
          </li>
        ))}
      </ol>
    </nav>
  );
}

const brandName = computed(() => {
  if (corpusOnly.value) return "Corpus";
  const local = bootstrap.value?.projects.find((p) => p.origin === "local");
  return (local?.name as string) || PROJECT_META?.name || "Project";
});

function Brand({ compact }: { compact?: boolean }) {
  return (
    <a class={`brand${compact ? " brand-compact" : ""}`} href="#/summary" aria-label={`${brandName.value} explorer home`}>
      <BrandMark /><span class="brand-name">{brandName.value}</span>
    </a>
  );
}

const MODES: { mode: ThemeMode; label: string; icon: typeof Sun }[] = [
  { mode: "system", label: "System", icon: Monitor },
  { mode: "light", label: "Light", icon: Sun },
  { mode: "dark", label: "Dark", icon: Moon },
];

/** The theme menu: System (the viewer's preference), Light or Dark, kept across visits. */
function ThemeMenu() {
  const [open, setOpen] = useState(false);
  const wrap = useRef<HTMLDivElement>(null);
  const button = useRef<HTMLButtonElement>(null);
  const mode = themeMode.value;
  const current = MODES.find((m) => m.mode === mode)!;
  // before the browser paints the menu: its keys work from the first frame it is on screen
  useLayoutEffect(() => {
    if (!open) return;
    const items = () => [...(wrap.current?.querySelectorAll<HTMLButtonElement>('[role="menuitemradio"]') || [])];
    (items().find((b) => b.getAttribute("aria-checked") === "true") || items()[0])?.focus();
    const onDown = (e: PointerEvent) => { if (!wrap.current?.contains(e.target as Node)) setOpen(false); };
    const onKey = (e: KeyboardEvent) => {
      if (e.key === "Escape") { e.preventDefault(); e.stopPropagation(); setOpen(false); button.current?.focus(); return; }
      if (e.key === "Tab") { setOpen(false); return; }
      if (["ArrowDown", "ArrowUp", "Home", "End"].includes(e.key)) {
        const list = items();
        const i = list.indexOf(document.activeElement as HTMLButtonElement);
        const n = e.key === "Home" ? 0 : e.key === "End" ? list.length - 1 : (i + (e.key === "ArrowDown" ? 1 : -1) + list.length) % list.length;
        list[n]?.focus();
        e.preventDefault();
      }
    };
    document.addEventListener("pointerdown", onDown, true);
    document.addEventListener("keydown", onKey, true);
    return () => { document.removeEventListener("pointerdown", onDown, true); document.removeEventListener("keydown", onKey, true); };
  }, [open]);
  const Current = current.icon;
  return (
    <div class="menu-wrap" ref={wrap}>
      <button ref={button} type="button" class="icon-btn theme-btn" aria-haspopup="menu" aria-expanded={open ? "true" : "false"}
        aria-label={`Theme: ${current.label}`} title={`Theme: ${current.label}${mode === "system" ? ` (${theme.value})` : ""}`}
        onClick={() => setOpen(!open)}>
        <Current size={16} />
      </button>
      {open && (
        <div class="menu" role="menu" aria-label="Theme">
          <div class="menu-label" aria-hidden="true">Theme</div>
          {MODES.map(({ mode: m, label, icon: I }) => (
            <button key={m} type="button" role="menuitemradio" aria-checked={mode === m ? "true" : "false"}
              onClick={() => { setThemeMode(m); setOpen(false); button.current?.focus(); }}>
              <I size={14} />{label}{mode === m && <Check size={14} class="menu-check" />}
            </button>
          ))}
        </div>
      )}
    </div>
  );
}

function TopBar() {
  const busy = pending.value;
  // The host site's home (--home-href, e.g. a landing page beside explore.html): a quiet control
  // at the head of the breadcrumbs, divided from them by a fine rule. Its name is its label.
  const home = PROJECT_META?.home;
  return (
    <header class={`explore-header topbar${home ? " has-home" : ""}`}>
      <div class={`route-progress${busy ? " on" : ""}`} aria-hidden="true" />
      <button type="button" id="nav-toggle" class="icon-btn nav-toggle" aria-controls="nav" aria-expanded={drawerOpen.value ? "true" : "false"}
        aria-label="Browse views" onClick={() => { drawerOpen.value = !drawerOpen.value; }}>
        {drawerOpen.value ? <X size={18} /> : <Menu size={18} />}
      </button>
      <Brand compact />
      {home && <a class="home-link" href={home.href} title={home.label}><ArrowLeft size={15} aria-hidden="true" /><span>{home.label}</span></a>}
      {home && <span class="topbar-divider" aria-hidden="true" />}
      <Foreign tag="h1" id="title" class="sr-only" text={document.title} />
      <Crumbs />
      <div class="topbar-spacer" />
      <button type="button" class="search-btn" onClick={() => openPalette()} aria-label="Search and jump (⌘K)" aria-keyshortcuts="Meta+K Control+K /">
        <Search size={14} /><span class="search-label">Search problems, views, tables…</span><kbd>⌘K</kbd>
      </button>
      <Foreign tag="span" id="stats" class="stats" attrs={{ "aria-live": "polite" }} />
      <Foreign tag="button" id="source" class="source-chip" attrs={{ type: "button", "aria-haspopup": "dialog" }} text="loading…" />
      <ThemeMenu />
      <button type="button" id="help-btn" class="icon-btn help-btn" aria-haspopup="dialog" aria-label="Help" title="Help"
        disabled={!legacy.value} onClick={() => void legacy.value?.helpDialog()}>
        <CircleHelp size={16} /><span class="help-label">Help</span>
      </button>
    </header>
  );
}

function Banner() {
  const err = runtimeError.value;
  const notice = snapshotNotice.value;
  if (!err && !notice) return null;
  if (notice) {
    // db.js showSnapshotUpdate: the view on screen stays as it was read (nothing is mixed)
    return (
      <div id="snapshot-update" class="banner banner-info note" role="status">
        <RefreshCw size={15} />
        <span>{notice === "open" ? "The database is being updated — Reload to try again." : "A newer snapshot was published — Reload to update."}</span>
        <button type="button" class="btn btn-primary" onClick={() => location.reload()}>Reload</button>
      </div>
    );
  }
  return (
    <div class="banner banner-warn" role="alert">
      <AlertTriangle size={15} /><span>{err}</span>
      <button type="button" class="btn" onClick={() => location.reload()}>Reload</button>
    </div>
  );
}

function Main() {
  const ref = useRef<HTMLElement>(null);
  useEffect(() => { if (ref.current) startOutlet(ref.current); }, []);
  return <MainEl mref={ref} />;
}
class MainEl extends Component<{ mref: { current: HTMLElement | null } }> {
  shouldComponentUpdate() { return false; }
  render() { return <main id="main" tabIndex={-1} ref={this.props.mref as never} />; }
}

export function App({ children }: { children?: ComponentChildren }) {
  useEffect(() => {
    const onKey = (e: KeyboardEvent) => {
      if (e.key === "Escape" && drawerOpen.value) { drawerOpen.value = false; document.getElementById("nav-toggle")?.focus(); }
    };
    document.addEventListener("keydown", onKey);
    return () => document.removeEventListener("keydown", onKey);
  }, []);
  return (
    <>
      <a class="skip-link" href="#main" onClick={(e) => { e.preventDefault(); document.getElementById("main")?.focus(); }}>Skip to content</a>
      <div class="explore-layout">
        <Sidebar />
        {drawerOpen.value && <div class="scrim" onClick={() => { drawerOpen.value = false; }} />}
        <div class="content">
          <TopBar />
          <Banner />
          <Main />
        </div>
      </div>
      <div id="drop">Drop a project.sqlite to open it</div>
      {children}
    </>
  );
}
