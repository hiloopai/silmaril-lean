// The SQL console: a highlighted editor (⌘/Ctrl+Enter runs the selection or everything), the
// schema at the side (click a table to query it, a column to insert it), starter queries, the
// time and row count of each run, results whose cells link the names they hold, and CSV/JSON
// copies. `#/sql/<statement>` opens a statement; a run writes it back to the URL. Results are
// kept for the open snapshot, so running a statement again is immediate.
import { useEffect, useMemo, useRef, useState } from "preact/hooks";
import { exec } from "../data/query";
import { legacy, tablesSig } from "../data/runtime";
import { bootstrap, problemShard } from "../data/shards";
import { shardApplies } from "../data/hooks";
import { copyText, hrefOf, ms, num } from "../lib/format";
import { navigate } from "../router";
import { registerNative, type NativeProps } from "../shell/outlet";
import { Check, Copy, Download, History, Play, Search, Table2 } from "../ui/icons";
import { cellText } from "../ui/table";

export const EXAMPLES: [string, string][] = [
  ["Tables", "SELECT name, type FROM sqlite_master WHERE type IN ('table','view') ORDER BY name;"],
  ["Problems with their verdict", "SELECT p.name, p.kind, s.summary, s.verdict FROM problems p LEFT JOIN summary s ON s.problem = p.name ORDER BY s.verdict, p.name LIMIT 200;"],
  ["Statuses by SZS code", "SELECT st.status, z.verdict AS szs_verdict, count(*) AS n FROM statuses st LEFT JOIN szs z ON z.code = st.status GROUP BY 1, 2;"],
  ["Proved edges", "SELECT parent, child, kind, via FROM edges WHERE via IS NOT NULL LIMIT 200;"],
  ["Axioms used by answers", "SELECT axiom, count(*) AS answers FROM answer_axioms GROUP BY axiom ORDER BY 2 DESC;"],
  ["Values and their files", "SELECT v.name, s.format, s.cid, ap.path FROM value_defs v JOIN value_sources s ON s.value = v.name JOIN artifacts a ON a.cid = s.cid LEFT JOIN artifact_paths ap ON ap.artifact = a.sid LIMIT 200;"],
];
const DEFAULT = EXAMPLES[0][1];
let lastSql = DEFAULT;
const HISTORY_KEY = "silmaril-explore-sql-history";

// ---------- highlighting ----------
const KW = new Set(("select from where and or not in is null as on join left right inner outer cross full group by order having limit offset " +
  "union all distinct case when then else end with recursive exists between like glob escape asc desc values insert update delete " +
  "create table view index drop pragma explain query plan using natural cast collate filter over partition window rows range " +
  "intersect except returning").split(" "));
const esc = (s: string) => s.replace(/[&<>]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;" }[c]!));
export function highlightSql(src: string): string {
  const re = /(--[^\n]*|\/\*[\s\S]*?(?:\*\/|$))|('(?:[^']|'')*'?)|("(?:[^"]|"")*"?|`[^`]*`?|\[[^\]]*\]?)|(\b\d+(?:\.\d+)?(?:e[+-]?\d+)?\b)|([A-Za-z_][\w$]*)(\s*\()?|([?:@$]\w*)/gi;
  let out = "", last = 0, m: RegExpExecArray | null;
  while ((m = re.exec(src))) {
    out += esc(src.slice(last, m.index));
    const [t] = m;
    if (m[1]) out += `<span class="tk-c">${esc(t)}</span>`;
    else if (m[2]) out += `<span class="tk-s">${esc(t)}</span>`;
    else if (m[3]) out += `<span class="tk-i">${esc(t)}</span>`;
    else if (m[4]) out += `<span class="tk-n">${esc(t)}</span>`;
    else if (m[5]) {
      const w = m[5], low = w.toLowerCase();
      out += KW.has(low) ? `<span class="tk-k">${esc(w)}</span>` : m[6] ? `<span class="tk-f">${esc(w)}</span>` : esc(w);
      if (m[6]) out += esc(m[6]);
    } else out += `<span class="tk-p">${esc(t)}</span>`;
    last = m.index + t.length;
  }
  return out + esc(src.slice(last));
}

// ---------- the editor ----------
function Editor({ value, onChange, onRun }: { value: string; onChange: (v: string) => void; onRun: (sel?: string) => void }) {
  const ta = useRef<HTMLTextAreaElement>(null);
  const pre = useRef<HTMLPreElement>(null);
  const gutter = useRef<HTMLDivElement>(null);
  const lines = value.split("\n").length;
  const sync = () => {
    if (!ta.current) return;
    if (pre.current) { pre.current.scrollTop = ta.current.scrollTop; pre.current.scrollLeft = ta.current.scrollLeft; }
    if (gutter.current) gutter.current.scrollTop = ta.current.scrollTop;
  };
  useEffect(sync, [value]);
  return (
    <div class="editor">
      <div class="editor-gutter" ref={gutter} aria-hidden="true">{Array.from({ length: Math.max(lines, 1) }, (_, i) => <div key={i}>{i + 1}</div>)}</div>
      <div class="editor-body">
        <pre class="editor-hl" ref={pre} aria-hidden="true" dangerouslySetInnerHTML={{ __html: highlightSql(value) + "\n" }} />
        <textarea id="sqltext" ref={ta} value={value} spellcheck={false} autocapitalize="off" autocomplete="off" aria-label="SQL statement"
          onInput={(e) => onChange((e.target as HTMLTextAreaElement).value)} onScroll={sync}
          onKeyDown={(e) => {
            const t = e.target as HTMLTextAreaElement;
            if (e.key === "Enter" && (e.metaKey || e.ctrlKey)) {
              e.preventDefault();
              onRun(t.selectionStart !== t.selectionEnd ? t.value.slice(t.selectionStart, t.selectionEnd) : undefined);
            } else if (e.key === "Tab" && !e.shiftKey && !e.metaKey && !e.ctrlKey) {
              e.preventDefault();
              const s = t.selectionStart;
              t.setRangeText("  ", s, t.selectionEnd, "end");
              onChange(t.value);
            }
          }} />
      </div>
    </div>
  );
}

// ---------- results ----------
function linker(): (v: unknown) => string | null {
  const idx = shardApplies.value ? problemShard.value : null;
  const names = bootstrap.value?.names || {};
  const sets: [string, Set<string>][] = (["value", "format", "machine", "artifact"] as const).map((k) => [k, new Set(names[k] || [])]);
  return (v) => {
    if (typeof v !== "string" || !v || v.length > 300) return null;
    if (idx?.byName.has(v)) return hrefOf("problem", v);
    for (const [k, s] of sets) if (s.has(v)) return hrefOf(k, v);
    return null;
  };
}

function csv(columns: string[], values: unknown[][]) {
  const q = (v: unknown) => { const s = v == null ? "" : v instanceof Uint8Array ? `blob(${v.length})` : String(v); return /[",\n]/.test(s) ? `"${s.replace(/"/g, '""')}"` : s; };
  return [columns.map(q).join(","), ...values.map((r) => r.map(q).join(","))].join("\n");
}

function Result({ r, index }: { r: { columns: string[]; values: unknown[][] }; index: number }) {
  const [copied, setCopied] = useState("");
  const link = useMemo(linker, [problemShard.value, bootstrap.value]);
  const SHOW = 2000;
  const shown = r.values.slice(0, SHOW);
  const flash = (k: string) => { setCopied(k); setTimeout(() => setCopied(""), 1200); };
  const json = () => JSON.stringify(r.values.map((v) => Object.fromEntries(r.columns.map((c, i) => [c, v[i] instanceof Uint8Array ? null : v[i]]))), null, 2);
  return (
    <div class="result">
      <div class="result-head">
        <span class="muted">{index > 0 ? `Result ${index + 1} · ` : ""}<b>{num(r.values.length)}</b> row{r.values.length === 1 ? "" : "s"} · {r.columns.length} column{r.columns.length === 1 ? "" : "s"}</span>
        <div class="result-actions">
          <button type="button" class="btn btn-ghost btn-sm" onClick={() => void copyText(csv(r.columns, r.values)).then(() => flash("csv"))}>{copied === "csv" ? <Check size={13} /> : <Copy size={13} />}CSV</button>
          <button type="button" class="btn btn-ghost btn-sm" onClick={() => void copyText(json()).then(() => flash("json"))}>{copied === "json" ? <Check size={13} /> : <Copy size={13} />}JSON</button>
          <button type="button" class="btn btn-ghost btn-sm" onClick={() => {
            const a = document.createElement("a");
            a.href = URL.createObjectURL(new Blob([csv(r.columns, r.values)], { type: "text/csv" }));
            a.download = "query.csv"; a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 1000);
          }}><Download size={13} />Download</button>
        </div>
      </div>
      <div class="tablebox result-table">
        <table>
          <thead><tr><th class="rownum" aria-label="row" />{r.columns.map((c, i) => <th key={i}>{c}</th>)}</tr></thead>
          <tbody>{shown.map((row, i) => (
            <tr key={i}><th class="rownum" scope="row">{i + 1}</th>{row.map((v, j) => {
              const h = link(v);
              return <td key={j} class={typeof v === "number" ? "num" : undefined}>{h ? <a href={h}>{String(v)}</a> : cellText(v)}</td>;
            })}</tr>
          ))}</tbody>
        </table>
      </div>
      {r.values.length > SHOW && <p class="muted small">Showing the first {num(SHOW)} of {num(r.values.length)} rows; copy or download for all of them.</p>}
    </div>
  );
}

// ---------- the schema at the side ----------
function SchemaSide({ onInsert, onQuery }: { onInsert: (s: string) => void; onQuery: (t: string) => void }) {
  const [filter, setFilter] = useState("");
  const [openT, setOpenT] = useState<string | null>(null);
  const objs = bootstrap.value?.objects || [...(tablesSig.value || [])].sort().map((n) => ({ name: n, type: "table" as const, rows: null, columns: [] as string[] }));
  const f = filter.trim().toLowerCase();
  const shown = objs.filter((o) => !f || o.name.toLowerCase().includes(f) || o.columns.some((c) => c.toLowerCase().includes(f)));
  return (
    <aside class="sql-side" aria-label="Schema">
      <div class="sql-side-head"><Table2 size={14} /><b>Schema</b><span class="muted small">{objs.length} objects</span></div>
      <label class="search-field small"><Search size={13} /><span class="sr-only">Filter tables</span>
        <input type="text" placeholder="Filter tables, columns…" value={filter} onInput={(e) => setFilter((e.target as HTMLInputElement).value)} /></label>
      <ul class="sql-tables">
        {shown.map((o) => (
          <li key={o.name}>
            <div class="sql-table-row">
              <button type="button" class="sql-table" aria-expanded={openT === o.name} onClick={() => setOpenT(openT === o.name ? null : o.name)} title={`${o.type} ${o.name}`}>
                <span class={`tt tt-${o.type}`}>{o.type === "view" ? "V" : "T"}</span><span class="mono">{o.name}</span>
              </button>
              {o.rows != null && <span class="muted tiny">{o.rows >= 10000 ? `${Math.round(o.rows / 1000)}k` : num(o.rows)}</span>}
              <button type="button" class="icon-btn tiny-btn" title={`Query ${o.name}`} aria-label={`Query ${o.name}`} onClick={() => onQuery(o.name)}><Play size={11} /></button>
            </div>
            {openT === o.name && (
              <ul class="sql-cols">
                {o.columns.length ? o.columns.map((c) => <li key={c}><button type="button" class="mono" onClick={() => onInsert(c)} title="Insert">{c}</button></li>)
                  : <li class="muted small"><a href={`#/schema/${encodeURIComponent(o.name)}`}>columns and indexes</a></li>}
                <li><a class="small" href={`#/schema/${encodeURIComponent(o.name)}`}>Schema page →</a></li>
              </ul>
            )}
          </li>
        ))}
      </ul>
    </aside>
  );
}

type Outcome = { at: number; sql: string; ms: number; result?: { columns: string[]; values: unknown[][] }[]; error?: string };

function Sql({ route, ready, fail }: NativeProps) {
  const [sql, setSql] = useState(route.arg || lastSql);
  const [out, setOut] = useState<Outcome | null>(null);
  const [running, setRunning] = useState(false);
  const [hist, setHist] = useState<string[]>(() => { try { return JSON.parse(localStorage.getItem(HISTORY_KEY) || "[]"); } catch { return []; } });
  const [showHist, setShowHist] = useState(false);
  const seq = useRef(0);
  const hasDb = !!legacy.value?.backend();

  const run = async (text = sql, write = true) => {
    const stmt = text.trim();
    if (!stmt || !legacy.value?.backend()) return;
    lastSql = text;
    const mine = ++seq.current;
    setRunning(true);
    const t0 = performance.now();
    try {
      const result = await exec(stmt, () => mine === seq.current);
      if (mine !== seq.current) return;
      setOut({ at: Date.now(), sql: stmt, ms: performance.now() - t0, result });
    } catch (e) {
      if (mine !== seq.current || (e as Error)?.name === "Superseded") return;
      // a newer snapshot: the first reading reopens the database (db.js); later, what is shown
      // stays as it was read, under the update banner
      if (legacy.value?.isSourceChanged(e)) { fail(e); ready("sql"); return; }
      setOut({ at: Date.now(), sql: stmt, ms: performance.now() - t0, error: String((e as Error)?.message || e) });
    } finally {
      if (mine === seq.current) setRunning(false);
      void legacy.value?.updateStats();
    }
    if (write) {
      const next = [stmt, ...hist.filter((h) => h !== stmt)].slice(0, 20);
      setHist(next);
      try { localStorage.setItem(HISTORY_KEY, JSON.stringify(next)); } catch { /* private mode */ }
      ran.current = text;
      navigate(`#/sql/${encodeURIComponent(text)}`, { replace: true });
    }
  };

  // a route with a statement (or the last one) runs when the database is open; the URL a run
  // writes back does not run it again
  const ran = useRef<string | null>(null);
  useEffect(() => {
    if (route.arg && route.arg !== sql) setSql(route.arg);
    if (!hasDb || (route.arg && route.arg === ran.current)) return;
    ran.current = route.arg || sql;
    void run(route.arg || sql, false);
  }, [route.arg, hasDb]);
  useEffect(() => { if (out) ready(out.ms < 30 ? "cache" : "sql"); }, [out, ready]);

  const insert = (s: string) => {
    const t = document.getElementById("sqltext") as HTMLTextAreaElement | null;
    if (!t) return setSql(sql + s);
    t.focus();
    t.setRangeText(s, t.selectionStart, t.selectionEnd, "end");
    setSql(t.value);
  };
  return (
    <div class="page sql-page">
      <div class="page-head">
        <p class="eyebrow">// sql console</p>
        <h2>SQL</h2>
        <nav class="tabs" aria-label="SQL pages"><a class="tab on" aria-current="page" href="#/sql">Query</a><a class="tab" href="#/schema">Schema</a><a class="tab" href="#/about">About</a></nav>
      </div>
      <div class="sql-layout">
        <SchemaSide onInsert={insert} onQuery={(t) => { const s = `SELECT * FROM "${t.replace(/"/g, '""')}" LIMIT 100;`; setSql(s); void run(s); }} />
        <div class="sql-main">
          <div class="examples" role="group" aria-label="Starter queries">
            {EXAMPLES.map(([label, s]) => <button type="button" key={label} class="chip" onClick={() => { setSql(s); void run(s); }}>{label}</button>)}
          </div>
          <div class="card editor-card">
            <Editor value={sql} onChange={setSql} onRun={(sel) => void run(sel ?? sql)} />
            <div class="editor-foot">
              <button type="button" id="run" class="btn btn-primary" disabled={!hasDb || running} onClick={() => void run()}>
                <Play size={13} />{running ? "Running…" : "Run"}<kbd>⌘↵</kbd>
              </button>
              <div class="hist-wrap">
                <button type="button" class="btn btn-ghost" aria-expanded={showHist} onClick={() => setShowHist(!showHist)} disabled={!hist.length}><History size={13} />History</button>
                {showHist && (
                  <ul class="menu" role="menu">
                    {hist.map((h) => <li key={h} role="none"><button type="button" role="menuitem" class="mono" onClick={() => { setShowHist(false); setSql(h); void run(h); }}>{h.length > 110 ? h.slice(0, 110) + "…" : h}</button></li>)}
                  </ul>
                )}
              </div>
              <span class="muted small grow">Read lazily over HTTP: a statement reads only the pages it touches; prefer LIMIT and indexed columns.</span>
              {out && <span class={`run-meta${out.error ? " bad" : ""}`}>{out.error ? "error" : `${num((out.result || []).reduce((a, r) => a + r.values.length, 0))} rows`} · {ms(out.ms)}</span>}
            </div>
          </div>
          <div id="sqlout" aria-live="polite" class={running ? "stale" : ""}>
            {!hasDb ? <p class="muted">Opening the database…</p>
              : !out ? <p class="muted">Run a statement to see its rows.</p>
                : out.error ? <div class="callout callout-bad" role="alert"><b>SQLite error</b><pre class="mono">{out.error}</pre></div>
                  : !out.result!.length ? <p class="muted">No result set (the statement returned no rows).</p>
                    : out.result!.map((r, i) => <Result key={`${out.at}-${i}`} r={r} index={i} />)}
          </div>
        </div>
      </div>
    </div>
  );
}

registerNative({ id: "sql", component: Sql, db: true });
