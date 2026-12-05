// The page chrome: top bar (brand, breadcrumbs, search, database, theme, help), the grouped
// sidebar (a drawer on narrow screens) and #main, whose content the outlet manages.
import { computed, effect, signal } from "@preact/signals";
import { Component, type ComponentChildren } from "preact";
import { useEffect, useRef } from "preact/hooks";
import { PROJECT_META } from "../config";
import { legacy, runtimeError, snapshotNotice } from "../data/runtime";
import { bootstrap, problemShard } from "../data/shards";
import { num } from "../lib/format";
import { corpusOnly, groupOf, navGroups, pageManifest, tabOf, titleOf } from "../nav";
import { route } from "../router";
import { AlertTriangle, ChevronDown, CircleHelp, Command, Icon, Menu, Moon, RefreshCw, Search, Sun, X } from "../ui/icons";
import { openPalette } from "./Palette";
import { pending, startOutlet } from "./outlet";

/** An element the runtime owns (it sets its content): rendered once, never diffed again. */
class Foreign extends Component<{ tag: "button" | "span" | "h1" | "div"; id: string; class?: string; attrs?: Record<string, string>; text?: string }> {
  shouldComponentUpdate() { return false; }
  render() {
    const { tag: Tag, id, class: cls, attrs, text } = this.props;
    return <Tag id={id} class={cls} {...(attrs || {})}>{text}</Tag>;
  }
}

// ---------- theme ----------
const THEME_KEY = "silmaril-explore-theme";
export const theme = signal<"dark" | "light">(document.documentElement.dataset.theme === "light" ? "light" : "dark");
effect(() => {
  document.documentElement.dataset.theme = theme.value;
  document.documentElement.style.colorScheme = theme.value;
});
export function toggleTheme() {
  theme.value = theme.value === "dark" ? "light" : "dark";
  try { localStorage.setItem(THEME_KEY, theme.value); } catch { /* private mode */ }
  window.dispatchEvent(new CustomEvent("explore:theme", { detail: theme.value }));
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
  if (g && !corpusOnly.value) parts.push({ label: g.title });
  parts.push({ label: titleOf(tab), href: `#/${tab}` });
  if (r.id !== tab) parts.push({ label: titleOf(r.id), href: r.path ? undefined : `#/${r.id}` });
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

function TopBar() {
  const busy = pending.value;
  return (
    <header class="explore-header topbar">
      <div class={`route-progress${busy ? " on" : ""}`} aria-hidden="true" />
      <button type="button" id="nav-toggle" class="icon-btn nav-toggle" aria-controls="nav" aria-expanded={drawerOpen.value ? "true" : "false"}
        aria-label="Browse views" onClick={() => { drawerOpen.value = !drawerOpen.value; }}>
        {drawerOpen.value ? <X size={18} /> : <Menu size={18} />}
      </button>
      <a class="brand" href="#/summary" aria-label={`${brandName.value} explorer home`}>
        <span class="logo" aria-hidden="true"><svg viewBox="0 0 24 24" width="18" height="18"><path d="M12 2 21 7v10l-9 5-9-5V7l9-5Z" fill="none" stroke="currentColor" stroke-width="1.6"/><path d="M12 2v20M3 7l9 5 9-5" fill="none" stroke="currentColor" stroke-width="1.2" opacity=".55"/></svg></span>
        <span class="brand-name">{brandName.value}</span>
        <span class="brand-tag">Explorer</span>
      </a>
      <Foreign tag="h1" id="title" class="sr-only" text={document.title} />
      <Crumbs />
      <div class="topbar-spacer" />
      <button type="button" class="search-btn" onClick={() => openPalette()} aria-label="Search and jump (⌘K)" aria-keyshortcuts="Meta+K Control+K /">
        <Search size={14} /><span class="search-label">Search problems, views, tables…</span><kbd>⌘K</kbd>
      </button>
      <Foreign tag="span" id="stats" class="stats" attrs={{ "aria-live": "polite" }} />
      <Foreign tag="button" id="source" class="source-chip" attrs={{ type: "button", "aria-haspopup": "dialog" }} text="loading…" />
      <button type="button" class="icon-btn" onClick={toggleTheme} aria-label={theme.value === "dark" ? "Switch to light theme" : "Switch to dark theme"} title="Theme">
        {theme.value === "dark" ? <Sun size={16} /> : <Moon size={16} />}
      </button>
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
      <TopBar />
      <Banner />
      <div class="explore-layout">
        <Sidebar />
        {drawerOpen.value && <div class="scrim" onClick={() => { drawerOpen.value = false; }} />}
        <div class="content"><Main /></div>
      </div>
      <div id="drop">Drop a project.sqlite to open it</div>
      {children}
    </>
  );
}
