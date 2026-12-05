// Every problem: search (name, title, module), filter by displayed status or kind, sort by any
// column, 100 a page; the state is in the URL (`#/problems?q=…&status=…&sort=…&page=…`). With
// explore-data/ the whole list is in memory and every change is immediate; otherwise the problem
// index is read once from SQLite and each page's titles are looked up by name.
import { useEffect, useMemo, useRef, useState } from "preact/hooks";
import { query } from "../data/query";
import { errorText, shardApplies, useAsync, useProblemIndex } from "../data/hooks";
import type { ProblemEntry } from "../data/shards";
import { num } from "../lib/format";
import { S } from "../lib/status";
import { setQuery } from "../router";
import { registerNative, type NativeProps } from "../shell/outlet";
import { prefetchHref } from "../shell/prefetch";
import { StatusBadge } from "../ui/badge";
import { CopyButton } from "../ui/copy";
import { Search, X } from "../ui/icons";
import { RouteSkeleton } from "../ui/skeleton";
import { DataTable, Pager, type Column, type Sort } from "../ui/table";

const PAGE = 100;
const STATUS_RANK = new Map(S.DISPLAY_ORDER.map((c, i) => [c, i]));

interface Row { e: ProblemEntry; title: string | null; module: string | null; detached: number | null }

function ProblemsList({ route, ready }: NativeProps) {
  const idx = useProblemIndex();
  const p = route.query;
  const urlQ = p.get("q") || "";
  const [q, setQ] = useState(urlQ);
  const typing = useRef(0);
  useEffect(() => { if (document.activeElement?.id !== "filter") setQ(urlQ); }, [urlQ]);
  useEffect(() => {
    if (q === urlQ) return;
    clearTimeout(typing.current);
    typing.current = window.setTimeout(() => setQuery({ q, page: null }, { replace: true, view: "problems" }), 250);
    return () => clearTimeout(typing.current);
  }, [q]);
  const status = p.get("status") || "";
  const kind = p.get("kind") || "";
  const sort: Sort | null = p.get("sort") ? { key: p.get("sort")!, dir: p.get("dir") === "desc" ? "desc" : "asc" } : null;
  const page = Math.max(0, Number(p.get("page") || 1) - 1);
  const needle = q.trim().toLowerCase();
  const fromShard = shardApplies.value;
  const sqlFound = useAsync<Set<string>>(needle && !fromShard ? `pq:${needle}` : null, async (live) => new Set((await query(
    "SELECT name FROM problems WHERE instr(lower(name), ?) > 0 OR instr(lower(coalesce(title, '')), ?) > 0 OR instr(lower(coalesce(module, '')), ?) > 0",
    [needle, needle, needle], live)).map((r) => String(r.name))));
  const data = idx.data;
  const kinds = useMemo(() => [...new Set((data?.list || []).map((e) => e.kind))].sort(), [data]);

  const all = useMemo(() => {
    if (!data) return null;
    let l = data.list;
    if (status) l = l.filter((e) => e.kind !== "group" && (status === "attention" ? !!e.st.attention.list : e.st.code === status));
    if (kind) l = l.filter((e) => e.kind === kind);
    if (needle) {
      if (fromShard) l = l.filter((e) => e.lower.includes(needle));
      else if (sqlFound.data) { const f = sqlFound.data; l = l.filter((e) => f.has(e.name)); }
    }
    if (sort) {
      const dir = sort.dir === "asc" ? 1 : -1;
      const val = (e: ProblemEntry): string | number => sort.key === "status" ? STATUS_RANK.get(e.st.code) ?? 99 : sort.key === "kind" ? e.kind
        : sort.key === "title" ? (e.title ?? "￿") : sort.key === "module" ? (e.module ?? "￿") : sort.key === "arity" ? e.arity ?? -1 : e.name;
      l = l.slice().sort((a, b) => { const x = val(a), y = val(b); return (x < y ? -1 : x > y ? 1 : 0) * dir || (a.name < b.name ? -1 : 1); });
    }
    return l;
  }, [data, status, kind, needle, fromShard, sqlFound.data, sort?.key, sort?.dir]);

  const off = all ? Math.min(page * PAGE, Math.max(0, Math.floor((all.length - 1) / PAGE) * PAGE)) : 0;
  const pageEntries = all ? all.slice(off, off + PAGE) : [];
  // titles, modules and detachment of this page (in the entries with explore-data/, else by name)
  const details = useAsync<Map<string, { title: string | null; module: string | null; detached: number | null }>>(
    pageEntries.length && pageEntries[0].title === undefined ? `pd:${pageEntries[0].name}:${pageEntries.length}` : null,
    async (live) => {
      const names = pageEntries.map((e) => e.name);
      const rows = await query(`SELECT name, title, module, detached FROM problems WHERE name IN (${names.map(() => "?").join(",")})`, names, live);
      return new Map(rows.map((r) => [String(r.name), { title: (r.title as string) ?? null, module: (r.module as string) ?? null, detached: (r.detached as number) ?? null }]));
    });
  const rows: Row[] = pageEntries.map((e) => {
    const d = e.title !== undefined ? e : details.data?.get(e.name);
    return { e, title: d?.title ?? null, module: d?.module ?? null, detached: d?.detached ?? null };
  });
  const settled = (!!all && (!needle || fromShard || (!!sqlFound.data && !sqlFound.stale))) || !!idx.error;
  useEffect(() => { if (settled) ready(fromShard ? "data" : "sql"); }, [settled, ready]);
  if (idx.error) return <p class="err">{errorText(idx.error)}</p>;
  if (!data) return <RouteSkeleton />;

  const cols: Column<Row>[] = [
    { key: "status", label: "status", nowrap: true, cell: (r) => <StatusBadge row={r.e.row} /> },
    { key: "name", label: "name", cell: (r) => (
      <span class="name-cell">
        <a class="mono" href={`#/problem/${encodeURIComponent(r.e.name)}`}>{r.e.name}</a>
        {r.detached ? <span class="tag" title="detached: not reachable from the root">detached</span> : null}
        <CopyButton text={r.e.name} label="Copy name" class="row-copy" />
      </span>) },
    { key: "kind", label: "kind", nowrap: true, cell: (r) => <span class="muted">{r.e.kind}</span> },
    { key: "arity", label: "params", num: true, nowrap: true, cell: (r) => r.e.arity ?? "" },
    { key: "title", label: "title", class: "wrap col-title", cell: (r) => r.title ?? <span class="null">—</span> },
    { key: "module", label: "module", class: "mono dim col-module", cell: (r) => r.module ? <span title={r.module}>{r.module}</span> : <span class="null">—</span> },
  ];
  const filtered = !!(status || kind || needle);
  return (
    <div class="page problems">
      <div class="page-head">
        <p class="eyebrow">// problems</p>
        <h2>Problems <span class="count">{num(data.list.length)}</span></h2>
        <p class="lede muted">Every problem and group of the project. Search names, titles and modules; filter by displayed status; click a column to sort.</p>
      </div>
      <div class="toolbar">
        <label class="search-field grow">
          <Search size={14} /><span class="sr-only">Filter problems</span>
          <input type="text" id="filter" placeholder="Filter by name, title or module…" autocomplete="off" aria-label="filter" value={q}
            onInput={(e) => setQ((e.target as HTMLInputElement).value)} />
          {q && <button type="button" class="icon-btn" aria-label="Clear the search" onClick={() => { setQ(""); setQuery({ q: null, page: null }, { replace: true }); }}><X size={13} /></button>}
        </label>
        <label class="field">status
          <select id="fstatus" value={status} onChange={(e) => setQuery({ status: (e.target as HTMLSelectElement).value, page: null })}>
            <option value="">any</option>
            {S.DISPLAY_ORDER.filter((c) => c !== "CON").map((c) => <option key={c} value={c}>{c}: {S.DISPLAY_CODES[c].text}</option>)}
            <option value="attention">needs attention</option>
          </select>
        </label>
        {kinds.length > 1 && (
          <div class="fpills" role="group" aria-label="kind">
            <button type="button" class={`fpill${!kind ? " on" : ""}`} onClick={() => setQuery({ kind: null, page: null })}>all</button>
            {kinds.map((k) => <button type="button" key={k} class={`fpill${kind === k ? " on" : ""}`} onClick={() => setQuery({ kind: kind === k ? null : k, page: null })}>{k}</button>)}
          </div>
        )}
      </div>
      <div class="table-head">
        <span id="range" class="muted">{all && all.length ? `rows ${num(off + 1)}–${num(off + pageEntries.length)} of ${num(all.length)}${filtered ? " matches" : ""}` : ""}</span>
        <div class="pager-btns">
          <button type="button" class="btn btn-ghost" id="prev" disabled={off === 0} onClick={() => setQuery({ page: String(off / PAGE) || null })}>← previous</button>
          <button type="button" class="btn btn-ghost" id="next" disabled={!all || off + PAGE >= all.length} onClick={() => setQuery({ page: String(off / PAGE + 2) })}>next →</button>
        </div>
      </div>
      <div id="list">
        <DataTable rows={rows} cols={cols} rowKey={(r) => r.e.name} sort={sort} stale={!settled}
          onSort={(s) => setQuery({ sort: s.key, dir: s.dir, page: null })}
          onRowHover={(r) => prefetchHref(`#/problem/${encodeURIComponent(r.e.name)}`)}
          empty={needle ? <>No problem matches “{q.trim()}”{status ? ` with status ${status}` : ""}.</> : "No problems."} />
      </div>
      {all && all.length > PAGE && <Pager offset={off} size={PAGE} total={all.length} onPage={(o) => setQuery({ page: String(o / PAGE + 1) })} label="Problems" />}
    </div>
  );
}

registerNative({ id: "problems", component: ProblemsList });
