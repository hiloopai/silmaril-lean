// Problems by namespace: `#/browse/<namespace>?status=OPN,CSA&outcome=weaker&attention=open&
// excluded=deprecated&q=json`. Child namespaces with their counts by displayed status, then the
// problems at this level; with a filter, every matching problem under the namespace as well.
// Filters apply as they change (the list is in memory) and are written to the URL.
import { useEffect, useMemo, useRef, useState } from "preact/hooks";
import { query } from "../data/query";
import { errorText, shardApplies, titlesOf, useAsync, useProblemIndex } from "../data/hooks";
import type { ProblemEntry, ProblemIndex } from "../data/shards";
import { num } from "../lib/format";
import { S, type NamespaceNode } from "../lib/status";
import { navigate, setQuery } from "../router";
import { registerNative, type NativeProps } from "../shell/outlet";
import { StatusBadge } from "../ui/badge";
import { Ident } from "../ui/ident";
import { Search, X } from "../ui/icons";
import { RouteSkeleton } from "../ui/skeleton";

const LIMIT = 500;
const OUTCOMES = ["contrary", "weaker", "pending", "stronger", "match", "none"] as const;
const ATTN: [string, string][] = [["any", "any list"], ["contrary", "contrary"], ["open", "open"], ["weaker", "less than expected"], ["stronger", "more than expected"]];
const EXCL: [string, string][] = [["any", "any reason"], ["deprecated", "deprecated"], ["expected-open", "expected to stay open"]];

interface Filter { codes: Set<string>; outcomes: Set<string>; attention: string; excluded: string; q: string; found?: Set<string> | null }

const listOf = (p: URLSearchParams, k: string) => p.getAll(k).flatMap((v) => v.split(",")).map((v) => v.trim()).filter(Boolean);
const filtered = (f: Filter) => !!(f.codes.size || f.outcomes.size || f.attention || f.excluded || f.q);

function matches(e: ProblemEntry, f: Filter) {
  if (!filtered(f)) return true;
  if (e.kind === "group") return false;
  if (!S.matchesFilter(e.st, { codes: f.codes, outcomes: f.outcomes })) return false;
  if (f.attention && (f.attention === "any" ? !e.st.attention.list : e.st.attention.list !== f.attention)) return false;
  if (f.excluded && (f.excluded === "any" ? !e.st.attention.excluded : e.st.attention.excluded !== f.excluded)) return false;
  if (f.q && !(f.found && f.found.has(e.name))) return false;
  return true;
}

const trees = new WeakMap<ProblemIndex, NamespaceNode>();
function treeOf(idx: ProblemIndex) {
  let t = trees.get(idx);
  if (!t) trees.set(idx, (t = S.namespaceTree(idx.list.map((e) => e.name))));
  return t;
}

function Counts({ entries, path, qs }: { entries: ProblemEntry[]; path: string; qs: URLSearchParams }) {
  const by = new Map<string, number>();
  for (const e of entries) if (e.kind !== "group") by.set(e.st.code, (by.get(e.st.code) || 0) + 1);
  return (
    <>{S.DISPLAY_ORDER.filter((c) => by.get(c)).map((c) => {
      const p = new URLSearchParams(qs);
      p.set("status", c);
      return <a key={c} class="st-link" href={`#/browse/${encodeURIComponent(path)}?${p}`} title={S.DISPLAY_CODES[c].text}><span class="st">{c} {by.get(c)}</span></a>;
    })}</>
  );
}

function Rows({ list }: { list: ProblemEntry[] }) {
  const titles = useAsync<Map<string, string | null>>(list.length ? `bt:${list.length}:${list[0].name}:${list[list.length - 1].name}` : null, () => titlesOf(list));
  if (!list.length) return <div class="empty">None.</div>;
  return (
    <div class="tablebox">
      <table class="browse-problems">
        <thead><tr><th class="nw">status</th><th>problem</th><th class="nw num">params</th><th>title</th></tr></thead>
        <tbody>{list.map((e) => (
          <tr key={e.name}>
            <td class="nw"><StatusBadge row={e.row} /></td>
            <td class="ident"><a href={`#/problem/${encodeURIComponent(e.name)}`}><Ident text={e.name} /></a>{e.kind === "group" && <span class="tag">group</span>}</td>
            <td class="num nw">{e.arity == null ? "" : e.arity}</td>
            <td class="wrap">{titles.data?.get(e.name) || ""}</td>
          </tr>
        ))}</tbody>
      </table>
    </div>
  );
}

function Browse({ route, ready }: NativeProps) {
  const idx = useProblemIndex();
  const path = route.path.replace(/\.$/, "");
  const p = route.query;
  const urlQ = (p.get("q") || "").trim();
  // the search box answers as it is typed; the URL follows (one history entry per search)
  const [q, setQ] = useState(urlQ);
  const typing = useRef(0);
  useEffect(() => { if (document.activeElement?.getAttribute("name") !== "q") setQ(urlQ); }, [urlQ]);
  useEffect(() => {
    if (q.trim() === urlQ) return;
    clearTimeout(typing.current);
    typing.current = window.setTimeout(() => setQuery({ q: q.trim() }, { replace: true, view: "browse" }), 250);
    return () => clearTimeout(typing.current);
  }, [q]);
  const f: Filter = { codes: new Set(listOf(p, "status")), outcomes: new Set(listOf(p, "outcome")), attention: p.get("attention") || "", excluded: p.get("excluded") || "", q: q.trim() };
  const needle = f.q.toLowerCase();
  const sqlFound = useAsync<Set<string>>(needle && !shardApplies.value ? `bq:${needle}` : null, async (live) => new Set((await query(
    "SELECT name FROM problems WHERE instr(lower(name), ?) > 0 OR instr(lower(coalesce(title, '')), ?) > 0 OR instr(lower(coalesce(module, '')), ?) > 0",
    [needle, needle, needle], live)).map((r) => String(r.name))));
  const data = idx.data;
  // a search answered by SQLite: until its answer arrives the previous one is shown (dimmed), and the
  // first one leaves the list unfiltered by name rather than empty
  f.found = !needle ? null : shardApplies.value && data ? new Set(data.list.filter((e) => e.lower.includes(needle)).map((e) => e.name)) : sqlFound.data || null;
  if (needle && !f.found) f.q = "";

  const view = useMemo(() => {
    if (!data || data.tooLarge) return null;
    const node = S.namespaceNode(treeOf(data), path);
    if (!node) return { node: null } as const;
    const items = (n: NamespaceNode) => S.namespaceItems(n).map((x) => data.byName.get(x)).filter(Boolean) as ProblemEntry[];
    const under = items(node);
    const matching = under.filter((e) => matches(e, f));
    const kids = [...node.children.values()].map((c) => {
      const all = items(c);
      return { c, all, m: all.filter((e) => matches(e, f)) };
    }).filter((k) => !filtered(f) || k.m.length).sort((a, b) => (a.c.name < b.c.name ? -1 : a.c.name > b.c.name ? 1 : 0));
    const here = node.items.map((x) => data.byName.get(x)).filter((e): e is ProblemEntry => !!e && matches(e, f));
    return { node, under, matching, kids, here };
  }, [data, path, p.toString(), f.q, f.found]);

  // a search read from SQLite settles with its own result (the previous one stays on screen meanwhile)
  const settled = (!!view && (!needle || shardApplies.value || (!!sqlFound.data && !sqlFound.stale))) || !!idx.error || !!data?.tooLarge;
  useEffect(() => { if (settled) ready(shardApplies.value ? "data" : "sql"); }, [settled, ready]);

  if (idx.error) return <p class="err">{errorText(idx.error)}</p>;
  if (!data) return <RouteSkeleton />;
  if (data.tooLarge) return <p class="muted">{num(data.tooLarge)} problems: too many to browse here; use the <a href="#/problems">problem list</a>.</p>;
  const qs = new URLSearchParams(p);
  const to = (np: string) => `#/browse/${encodeURIComponent(np)}${qs.toString() ? "?" + qs : ""}`;
  const parts = path ? S.splitName(path) : [];
  const toggle = (key: "status" | "outcome", value: string, on: boolean) => {
    const cur = new Set(listOf(p, key));
    if (on) cur.add(value); else cur.delete(value);
    setQuery({ [key]: [...cur] });
  };
  const nprob = (l: ProblemEntry[]) => l.filter((e) => e.kind !== "group").length;
  return (
    <div class="page browse">
      <div class="page-head">
        <h2>Browse</h2>
        <nav class="crumbs" aria-label="namespace">
          <a href={to("")}>all</a>
          {parts.map((part, i) => (
            <span key={i}> . {i === parts.length - 1
              ? <span aria-current="page"><code>{part}</code></span>
              : <a href={to(parts.slice(0, i + 1).join("."))}><code>{part}</code></a>}</span>
          ))}
        </nav>
      </div>
      <form id="bfilter" class="filters-panel" onSubmit={(e) => e.preventDefault()}>
        <div class="filter-row">
          <span class="filter-label">Status <a href="#/statuses" class="link-quiet">(meanings)</a></span>
          <div class="fpills" role="group" aria-label="status">
            {S.DISPLAY_ORDER.filter((c) => c !== "CON").map((c) => (
              <label key={c} class={`fpill${f.codes.has(c) ? " on" : ""}`} title={S.DISPLAY_CODES[c].text}>
                <input type="checkbox" name="status" value={c} checked={f.codes.has(c)} onChange={(e) => toggle("status", c, (e.target as HTMLInputElement).checked)} />{c}
              </label>
            ))}
          </div>
        </div>
        <div class="filter-row">
          <span class="filter-label">Compared with the expectation</span>
          <div class="fpills" role="group" aria-label="compared with the expectation">
            {OUTCOMES.map((o) => (
              <label key={o} class={`fpill${f.outcomes.has(o) ? " on" : ""}`}>
                <input type="checkbox" name="outcome" value={o} checked={f.outcomes.has(o)} onChange={(e) => toggle("outcome", o, (e.target as HTMLInputElement).checked)} />
                {o === "pending" ? "nothing established yet" : S.OUTCOMES[o].label}
              </label>
            ))}
          </div>
        </div>
        <div class="filter-row filter-row-inline">
          <label class="field">Needs attention
            <select name="attention" value={f.attention} onChange={(e) => setQuery({ attention: (e.target as HTMLSelectElement).value })}>
              <option value="">—</option>{ATTN.map(([v, t]) => <option key={v} value={v}>{t}</option>)}
            </select>
          </label>
          <label class="field">Left out
            <select name="excluded" value={f.excluded} onChange={(e) => setQuery({ excluded: (e.target as HTMLSelectElement).value })}>
              <option value="">—</option>{EXCL.map(([v, t]) => <option key={v} value={v}>{t}</option>)}
            </select>
          </label>
          <label class="search-field grow">
            <Search size={14} /><span class="sr-only">Name or title</span>
            <input type="text" name="q" value={q} placeholder="Name, title or module…" autocomplete="off" onInput={(e) => setQ((e.target as HTMLInputElement).value)} />
          </label>
          <button type="button" id="bclear" class="btn btn-ghost" disabled={!filtered(f) && !q} onClick={() => { setQ(""); navigate("#/browse/" + encodeURIComponent(path)); }}><X size={14} />Clear</button>
        </div>
      </form>
      {!view?.node ? <p class="err">no namespace {path}</p> : (
        <div class={idx.stale || (needle && !shardApplies.value && (!sqlFound.data || sqlFound.stale)) ? "stale" : ""}>
          <p class="muted" id="bsummary">
            {num(nprob(view.matching))} of {num(nprob(view.under))} problems{view.under.length > nprob(view.under) ? ` (and ${num(view.under.length - nprob(view.under))} groups)` : ""} under{" "}
            {path ? <code>{path}</code> : "all namespaces"}{filtered(f) ? " match the filter" : ""}.{" "}
            <Counts entries={view.matching} path={path} qs={qs} />
          </p>
          {view.kids.length > 0 && (
            <section class="section">
              <h3>Namespaces <span class="count">{num(view.kids.length)}</span></h3>
              <div class="tablebox">
                <table class="ns-table" id="bnamespaces">
                  <thead><tr><th>namespace</th><th class="nw num">problems</th><th class="nw num">needs attention</th><th>by status</th></tr></thead>
                  <tbody>{view.kids.map((k) => {
                    const att = k.m.filter((e) => e.kind !== "group" && e.st.attention.list).length;
                    return (
                      <tr key={k.c.path}>
                        <td class="ns-name ident"><a href={to(k.c.path)}><Ident text={`${k.c.name}.`} /></a></td>
                        <td class="num nw">{num(nprob(k.m))}{filtered(f) ? <span class="muted"> / {num(nprob(k.all))}</span> : null}</td>
                        <td class="num nw">{att ? <a href={`#/browse/${encodeURIComponent(k.c.path)}?attention=any`}>{num(att)}</a> : <span class="muted">0</span>}</td>
                        <td class="counts"><Counts entries={k.m} path={k.c.path} qs={qs} /></td>
                      </tr>
                    );
                  })}</tbody>
                </table>
              </div>
            </section>
          )}
          {view.here.length > 0 && (
            <section class="section">
              <h3>Problems in <code>{path || "(top level)"}</code> <span class="count">{num(view.here.length)}</span></h3>
              <Rows list={view.here} />
            </section>
          )}
          {filtered(f) && (
            <section class="section">
              <h3>Every matching problem under {path ? <code>{path}</code> : "all namespaces"} <span class="count">{num(view.matching.length)}</span></h3>
              <Rows list={view.matching.slice(0, LIMIT)} />
              {view.matching.length > LIMIT && <p class="muted small">The first {LIMIT}.</p>}
            </section>
          )}
        </div>
      )}
    </div>
  );
}

registerNative({ id: "browse", component: Browse });
