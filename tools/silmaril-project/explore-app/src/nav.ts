// The information architecture: groups of views in the sidebar and the command palette. A view
// is listed when the open database (or explore-data/) has what it shows; a view another task
// registers with a navigation position and no group here is listed under More. Every route stays
// reachable by its link whether or not it is listed.
import { computed } from "@preact/signals";
import { bootstrap, manifest } from "./data/shards";
import { legacy, navVersion, ownOpen, tablesSig } from "./data/runtime";

export type Icon =
  | "gauge" | "trend" | "graph" | "folder" | "list" | "sigma" | "logic" | "system" | "translate" | "language"
  | "corpus" | "compiler" | "ir" | "c" | "chip" | "wasm" | "flask" | "box" | "test" | "machine"
  | "file" | "format" | "value" | "terminal" | "table" | "book" | "info" | "dot";

export interface NavItem { id: string; title: string; icon: Icon; hint: string; when?: (t: Avail) => boolean }
export interface NavGroup { key: string; title: string; items: NavItem[] }

export interface Avail { has(t: string): boolean; rows(t: string): number | null; known: boolean }

const any = (...ts: string[]) => (a: Avail) => ts.some((t) => a.has(t) && a.rows(t) !== 0);

export const hasLeanInstances = (a: Avail) =>
  a.has("lean_classes") && a.has("lean_instances") && a.has("lean_instance_registrations");

export const GROUPS: NavGroup[] = [
  { key: "overview", title: "Overview", items: [
    { id: "summary", title: "Summary", icon: "gauge", hint: "Project dashboard: totals, verdicts and what needs attention" },
    { id: "progress", title: "Progress", icon: "trend", hint: "Every family of the project: holds, fails, open", when: any("problems") },
    { id: "graph", title: "Graph", icon: "graph", hint: "The problem DAG from the root", when: any("edges") },
  ] },
  { key: "problems", title: "Problems & proofs", items: [
    { id: "browse", title: "Browse", icon: "folder", hint: "Problems by namespace, with status filters", when: any("problems") },
    { id: "problems", title: "Problems", icon: "list", hint: "Every problem: search, filter by status, sort", when: any("problems") },
    { id: "lean-instances", title: "Lean instances", icon: "system", hint: "Lean type classes and registered instance rules, including imports", when: hasLeanInstances },
  ] },
  { key: "logic", title: "Logic & models", items: [
    { id: "formal", title: "Formal", icon: "sigma", hint: "Formal rows: systems, presentations, properties, derivations", when: any("logic_rows", "derivation_systems", "logic_properties") },
    { id: "logics", title: "Logics", icon: "logic", hint: "Institutions, comorphisms, rooms and corridors", when: any("institutions") },
    { id: "systems", title: "Systems", icon: "system", hint: "Consequence systems", when: any("consequence_systems") },
    { id: "interpretations", title: "Interpretations", icon: "translate", hint: "Artifacts read as languages or systems", when: any("consequence_interpretations", "language_interpretations") },
    { id: "languages", title: "Languages", icon: "language", hint: "Languages and their constructions", when: any("languages") },
  ] },
  { key: "toolchain", title: "Programs & binaries", items: [
    { id: "corpus", title: "Corpus", icon: "corpus", hint: "The public binary corpus", when: any("corpus_artifacts") },
    { id: "compiler", title: "Compiler", icon: "compiler", hint: "Compiler explorer fixtures" },
    { id: "ir", title: "IR", icon: "ir", hint: "Typed IR families, subsets and models", when: any("ir_families") },
    { id: "c-artifacts", title: "C", icon: "c", hint: "C artifacts and their checks" },
    { id: "elf", title: "ELF", icon: "chip", hint: "ELF files: regions, functions, theorems" },
    { id: "wasm", title: "Wasm", icon: "wasm", hint: "Wasm components, modules and function CFGs" },
    { id: "wast", title: "WAST", icon: "flask", hint: "The spec test-suite slice" },
    { id: "containers", title: "Containers", icon: "box", hint: "Container worked examples" },
    { id: "component-tests", title: "Component tests", icon: "test", hint: "Component test runs and the oracle" },
    { id: "machines", title: "Machines", icon: "machine", hint: "Finite machine documents", when: any("machines") },
  ] },
  { key: "data", title: "Project data", items: [
    { id: "artifacts", title: "Artifacts", icon: "file", hint: "Registered blobs by CID", when: any("artifacts") },
    { id: "formats", title: "Formats", icon: "format", hint: "Parsers, laws and families", when: any("formats") },
    { id: "values", title: "Values", icon: "value", hint: "Named values read under formats", when: any("value_defs") },
    { id: "sql", title: "SQL", icon: "terminal", hint: "Query the database (⌘/Ctrl+Enter runs)" },
  ] },
];

/** Routes that are not in the sidebar but are views of their own (palette, breadcrumbs). */
export const EXTRA: NavItem[] = [
  { id: "statuses", title: "Status codes", icon: "info", hint: "What THM, CTH, TAU, UNS, SAT, CSA, NOC, OPN mean" },
  { id: "schema", title: "Schema", icon: "table", hint: "Every table and view, with columns and indexes" },
  { id: "about", title: "About", icon: "info", hint: "What this page is and how it is made" },
];

/** The view ids whose section in the sidebar a detail route highlights (`registerView` tab). */
export const TAB_OF: Record<string, string> = {
  statuses: "summary", docs: "summary", problem: "problems", source: "problems", value: "values", format: "formats",
  artifact: "artifacts", machine: "machines", schema: "sql", about: "sql",
};

export const avail = computed<Avail>(() => {
  navVersion.value;
  const t = tablesSig.value;
  const boot = bootstrap.value;
  const counts = new Map((boot?.objects || []).map((o) => [o.name, o.rows]));
  if (t) return { has: (n) => t.has(n), rows: (n) => (counts.has(n) ? counts.get(n)! : null), known: true };
  if (boot) return { has: (n) => counts.has(n), rows: (n) => counts.get(n) ?? null, known: true };
  return { has: () => true, rows: () => null, known: false };
});

/** The published manifest, while the open database is the page's own (else live discovery). */
export const pageManifest = computed(() => (ownOpen.value ? manifest.value : null));

/** A standalone corpus database (corpus tables, no project): only Corpus and SQL. */
export const corpusOnly = computed(() => pageManifest.value?.projectMeta.corpusOnly ??
  (avail.value.known && avail.value.has("corpus_artifacts") && !avail.value.has("projects")));

export interface ShownGroup { key: string; title: string; items: NavItem[] }

export const navGroups = computed<ShownGroup[]>(() => {
  navVersion.value;
  const a = avail.value;
  const l = legacy.value;
  if (corpusOnly.value) {
    return [{ key: "corpus", title: "Corpus", items: [GROUPS[3].items[0], GROUPS[4].items[3]] }];
  }
  const registered = l?.views;
  const man = pageManifest.value;
  // the manifest says which collections have records (registries and the files next to the page);
  // a view it does not list, or another database, is decided by the tables
  const has = (i: NavItem) => (man && man.views[i.id] ? man.views[i.id].available : !i.when || !a.known || i.when(a));
  const listed = (i: NavItem) => has(i) && (!registered || registered.has(i.id) || NATIVE_IDS.has(i.id));
  const groups: ShownGroup[] = GROUPS.map((g) => ({ ...g, items: g.items.filter(listed) })).filter((g) => g.items.length);
  if (registered) {
    const known = new Set(GROUPS.flatMap((g) => g.items.map((i) => i.id)));
    const more = [...registered.values()].filter((v) => typeof v.nav === "number" && !known.has(v.id))
      .sort((x, y) => (x.nav as number) - (y.nav as number))
      .map((v): NavItem => ({ id: v.id, title: v.title, icon: "dot", hint: v.title }));
    if (more.length) groups.push({ key: "more", title: "More", items: more });
  }
  return groups;
});

/** Views the shell draws itself (views/*.tsx); the rest are the runtime's. */
export const NATIVE_IDS = new Set<string>();

export function titleOf(id: string): string {
  for (const g of GROUPS) for (const i of g.items) if (i.id === id) return i.title;
  for (const i of EXTRA) if (i.id === id) return i.title;
  return legacy.value?.views.get(id)?.title || id;
}

/** The sidebar entry a route belongs to. */
export function tabOf(id: string): string {
  return legacy.value?.views.get(id)?.tab || TAB_OF[id] || id;
}

export function groupOf(id: string): NavGroup | undefined {
  const tab = tabOf(id);
  return GROUPS.find((g) => g.items.some((i) => i.id === tab));
}
