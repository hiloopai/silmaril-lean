import { useLayoutEffect } from "preact/hooks";
import { errorText, useAsync } from "../data/hooks";
import { addPrecomputed, isCached, query } from "../data/query";
import { legacy, precomputedOpen } from "../data/runtime";
import { routeQueryFile } from "../data/shards";
import { num } from "../lib/format";
import { avail, hasLeanInstances } from "../nav";
import { hrefFor, setQuery, type Route } from "../router";
import { registerNative, type NativeProps } from "../shell/outlet";
import { Search, X } from "../ui/icons";
import { Ident } from "../ui/ident";
import { SkeletonRows } from "../ui/skeleton";
import { DataTable, Pager, type Column } from "../ui/table";

const ID = "lean-instances";
const PAGE = 50;
type Live = () => boolean;
type Target = { decl: string; module: string; rules?: number; registrations?: number };
type Registration = { decl: string; module: string; registration_module: string; kind: string; scope: string; priority: string };

// Only run the aggregate at site generation (hot-queries.json). On a different database
// cache the class directory once in indexed batches. A direct link needs only one class.
const DIRECTORY = "SELECT c.decl, c.module, " +
  "(SELECT count(*) FROM lean_instances i WHERE i.class_decl = c.decl) AS rules, " +
  "(SELECT count(*) FROM lean_instances i JOIN lean_instance_registrations r USING (decl) WHERE i.class_decl = c.decl) AS registrations " +
  "FROM lean_classes c ORDER BY c.decl LIMIT 20001";

async function targets(name: string, live: Live): Promise<Target[]> {
  const file = precomputedOpen.value && routeQueryFile(ID);
  if (file) {
    await addPrecomputed(file);
    if (isCached("query", DIRECTORY)) {
      const all = await query(DIRECTORY, [], live) as Target[];
      if (all.length < 20001) return name ? all.filter((c) => c.decl === name) : all;
    }
  }
  if (name) return await query("SELECT decl, module FROM lean_classes WHERE decl = ?", [name], live) as Target[];
  const all: Target[] = [];
  for (;;) {
    const batch = await query("SELECT decl, module FROM lean_classes WHERE decl > ? ORDER BY decl LIMIT 512",
      [all.at(-1)?.decl || ""], live) as Target[];
    all.push(...batch);
    if (batch.length < 512) return all;
  }
}

// The whole registration key breaks ties, even across pages of the same rule. Keep the
// explicit decl bound for SQLite's (class_decl, decl) index and preserve 64-bit priorities.
const keys = ["i.decl", "r.registration_module", "r.kind", "r.scope", "r.priority"];
const cursor = (r: Registration) => JSON.stringify([r.decl, r.registration_module, r.kind, r.scope, r.priority]);
async function registrations(route: Route, live: Live) {
  const p = route.query;
  const args = [route.path];
  let where = "i.class_decl = ?";
  if (p.get("rule")) {
    where += " AND i.decl = ?";
    args.push(p.get("rule")!);
  }
  if (p.get("q")) {
    const fields = ["i.decl", "i.module", "r.registration_module", "r.scope"];
    where += " AND (" + fields.map((f) => `instr(lower(${f}), lower(?))`).join(" OR ") + ")";
    args.push(...fields.map(() => p.get("q")!));
  }
  const back = p.has("before");
  const anchor = p.get("before") || p.get("after");
  if (anchor) {
    const key = JSON.parse(anchor);
    if (!Array.isArray(key) || key.length !== keys.length || key.some((v) => typeof v !== "string")) {
      throw new Error("Invalid registration page.");
    }
    const op = back ? "<" : ">";
    where += ` AND i.decl ${op}= ? AND (${keys.join(", ")}) ${op} (?, ?, ?, ?, CAST(? AS INTEGER))`;
    args.push(key[0], ...key);
  }
  const order = keys.map((k) => back ? k + " DESC" : k).join(", ");
  const rows = await query("SELECT i.decl, i.module, r.registration_module, r.kind, r.scope, CAST(r.priority AS TEXT) AS priority " +
    "FROM lean_instances i JOIN lean_instance_registrations r USING (decl) " +
    `WHERE ${where} ORDER BY ${order} LIMIT ${PAGE + 1}`, args, live) as Registration[];
  const more = rows.length > PAGE;
  if (more) rows.pop();
  if (back) rows.reverse();
  return { rows, prev: back ? more : !!anchor, next: back ? !!anchor : more };
}

const ident = (text: string) => <span class="mono wrap"><Ident text={text} /></span>;
const counts = (rules: number, regs: number) =>
  `${num(rules)} distinct rule${rules === 1 ? "" : "s"} · ${num(regs)} registration${regs === 1 ? "" : "s"}`;

function Classes({ all, route }: { all: Target[]; route: Route }) {
  const q = route.query.get("q") || "";
  const needle = q.trim().toLowerCase();
  const matches = all.filter((c) => c.decl.toLowerCase().includes(needle) || c.module.toLowerCase().includes(needle));
  const page = Math.min(Number.parseInt(route.query.get("page") || "1", 10) || 1, Math.ceil(matches.length / PAGE));
  const off = Math.max(0, page - 1) * PAGE;
  const cols: Column<Target>[] = [
    { key: "decl", label: "Target class", cell: (c) => <a href={hrefFor(ID, c.decl)}>{ident(c.decl)}</a> },
    { key: "module", label: "Defining module", class: "dim", cell: (c) => ident(c.module) },
  ];
  if (all[0]?.rules != null) cols.push(
    { key: "rules", label: "Distinct rules", num: true }, { key: "registrations", label: "Registrations", num: true });
  const search = (q: string) => setQuery({ q, page: null }, { replace: true });
  return <>
    <div class="toolbar">
      <label class="search-field grow"><Search size={14} />
        <input type="text" aria-label="Filter classes" placeholder="Filter by class or defining module…" value={q}
          onInput={(e) => search(e.currentTarget.value)} />
        {q && <button class="icon-btn" aria-label="Clear search" onClick={() => search("")}><X size={13} /></button>}
      </label>
    </div>
    <Pager label="Classes" offset={off} size={PAGE} total={matches.length}
      onPage={(n) => setQuery({ page: n ? String(1 + n / PAGE) : null })} />
    <DataTable class="lean-classes" cols={cols} rows={matches.slice(off, off + PAGE)} rowKey={(c) => c.decl}
      empty={all.length ? "No matching classes." : "No Lean classes in this database."} />
  </>;
}

function Rules({ route, result }: { route: Route; result?: Awaited<ReturnType<typeof registrations>> }) {
  const base = hrefFor(ID, route.path);
  const q = route.query.get("q") || "";
  const rule = route.query.get("rule");
  const cols: Column<Registration>[] = [
    { key: "decl", label: "Rule / defining module", width: "45%", cell: (r) => <>
      <a href={base + "?" + new URLSearchParams({ rule: r.decl })}>{ident(r.decl)}</a>
      <div class="muted">{ident(r.module)}</div></> },
    { key: "registration_module", label: "Registering module", cell: (r) => ident(r.registration_module) },
    { key: "kind", label: "Kind / namespace", cell: (r) => <>
      <span class="tag">{r.kind}</span>{r.scope && <div>{ident(r.scope)}</div>}</> },
    { key: "priority", label: "Priority", num: true },
  ];
  const rows = result?.rows;
  return <>
    {rule && <p>Rule {ident(rule)} · <a href={base}>All rules for this class</a></p>}
    <form class="toolbar" onSubmit={(e) => {
      e.preventDefault();
      setQuery({ q: String(new FormData(e.currentTarget).get("q")).trim(), after: null, before: null });
    }}>
      <label class="search-field grow"><Search size={14} />
        <input key={q} type="text" name="q" aria-label="Search registrations"
          placeholder="Rule, module or namespace…" defaultValue={q} />
      </label>
      <button class="btn" type="submit">Search</button>
      {q && <button class="btn btn-ghost" type="button" onClick={() => setQuery({ q: null, after: null, before: null })}>Clear</button>}
    </form>
    {!rows ? <SkeletonRows /> : <>
      <div class="pager" role="navigation" aria-label="Registration pages">
        <span class="pager-count" aria-live="polite">On this page · {counts(new Set(rows.map((r) => r.decl)).size, rows.length)}</span>
        <div class="pager-btns">
          <button class="btn btn-ghost" disabled={!rows.length || !result.prev}
            onClick={() => setQuery({ before: cursor(rows[0]), after: null })}>← Prev</button>
          <button class="btn btn-ghost" disabled={!rows.length || !result.next}
            onClick={() => setQuery({ after: cursor(rows.at(-1)!), before: null })}>Next →</button>
        </div>
      </div>
      <DataTable class="lean-registrations" rows={rows} cols={cols} rowKey={cursor}
        empty={route.query.size ? <>No matching registrations. <a href={base}>Show all</a></> : "No registrations target this class."} />
    </>}
  </>;
}

function LeanInstances({ route, ready, fail }: NativeProps) {
  const available = hasLeanInstances(avail.value);
  const name = route.path;
  const classes = useAsync(available ? ID + ":" + name : null, (live) => targets(name, live));
  const all = classes.stale ? undefined : classes.data;
  const target = name ? all?.[0] : undefined;
  const rules = useAsync(available && name ? "registrations:" + route.rest : null, (live) => registrations(route, live));
  const result = rules.stale ? undefined : rules.data;
  const error = classes.error || rules.error;
  useLayoutEffect(() => {
    if (error && legacy.value?.isSourceChanged(error)) fail(error);
    if (error || !available || (all && (!name || result))) ready(!name && all?.[0]?.rules != null ? "data" : "sql");
  }, [available, name, all, result, error, ready]);
  useLayoutEffect(() => { window.scrollTo(0, 0); }, [name]);

  const ruleCount = precomputedOpen.value ? avail.value.rows("lean_instances") : null;
  const registrationCount = precomputedOpen.value ? avail.value.rows("lean_instance_registrations") : null;
  return <div class="page lean-instances">
    <div class="page-head">
      <h2>Lean instances{name && <> for {ident(name)}</>}</h2>
      {target && <p class="muted">Class defined in {ident(target.module)}</p>}
      <p class="lede muted">{name
        ? "Each row is a persisted registration. Scoped rules can be dormant. Activation depends on the importer."
        : <>Browse type classes and registered rules across the project and its imports. Project problem instances appear under <a href="#/problems">Problems</a>.</>}</p>
      {!name && available && all && ruleCount != null && registrationCount != null &&
        <p>Registry total · {num(all.length)} classes · {counts(ruleCount, registrationCount)}</p>}
      {target?.rules != null && <p>Class total · {counts(target.rules, target.registrations!)}</p>}
    </div>
    {!available ? <div class="empty">This database has no Lean instance registry. Regenerate the project dump and SQLite export to include it.</div>
      : error ? <p class="err">{errorText(error)}</p>
      : !all ? <SkeletonRows />
      : !name ? <Classes all={all} route={route} />
      : !target ? <div class="empty">Unknown target. <a href={hrefFor(ID)}>Browse classes</a></div>
      : <Rules key={name} route={route} result={result} />}
  </div>;
}

registerNative({ id: ID, component: LeanInstances, db: true });
