// The landing page: what the project is, its totals and verdicts, what needs attention (each card
// opens the filtered browser), the open problems with search and pages, and where to go next.
// With explore-data/ it is drawn from memory before SQLite has opened.
import { useEffect, useMemo, useState } from "preact/hooks";
import { PROJECT_META, SOURCE } from "../config";
import { query } from "../data/query";
import { legacy } from "../data/runtime";
import { bootstrap } from "../data/shards";
import { errorText, shardApplies, useAsync, useProblemIndex, titlesOf } from "../data/hooks";
import type { ProblemEntry } from "../data/shards";
import { num } from "../lib/format";
import { S } from "../lib/status";
import { corpusOnly, GROUPS, NATIVE_IDS, navGroups } from "../nav";
import { StatusBadge } from "../ui/badge";
import { Ident } from "../ui/ident";
import { ArrowRight, BookOpen, ExternalLink, Search } from "../ui/icons";
import { RouteSkeleton } from "../ui/skeleton";
import { Section } from "../ui/table";
import { registerNative, type NativeProps } from "../shell/outlet";
import { LegacyHtml } from "./legacy-html";

export const ATTENTION = [
  { key: "contrary", title: "Contrary to expectation", text: "the established statuses contradict the expected status, or a finding classifies the refutation as a genuine error" },
  { key: "open", title: "Open", text: "nothing is established yet (OPN, UNK)" },
  { key: "weaker", title: "Less information than expected", text: "something is established and consistent with the expectation, but not the expectation itself (e.g. CSA where UNS is expected)" },
  { key: "stronger", title: "More information than expected", text: "the established statuses entail the expected status and say more (e.g. TAU where SAT is expected, or anything where OPN is expected)" },
] as const;
export const EXCLUDED: Record<string, { title: string; text: string }> = {
  deprecated: { title: "Deprecated", text: "marked wrong by a deprecation record; kept for the record" },
  "expected-open": { title: "Expected to stay open", text: "an expected_open marking gives a metatheoretic reason about Lean's own theory (independence of it, or its own consistency)" },
};
export function browseHref(path: string, params?: Record<string, string>) {
  const qs = new URLSearchParams(params || {}).toString();
  return "#/browse/" + encodeURIComponent(path || "") + (qs ? "?" + qs : "");
}

const OPEN_PAGE = 40;
const FEATURED: Record<string, { description: string; featured: string[] }> = {
  overview: { description: "Check progress by family and follow the proof graph from the root.", featured: ["progress", "graph"] },
  problems: { description: "Find open problems by namespace and status, or search every problem.", featured: ["browse", "problems"] },
  logic: { description: "Browse formal systems, their interpretations, and the Lean theorems about them.", featured: ["formal", "logics", "systems"] },
  toolchain: { description: "Inspect compiler fixtures, executable artifacts, and the evidence recorded for them.", featured: ["corpus", "compiler", "elf", "wasm"] },
  data: { description: "Find registered files, inspect their formats, or query the SQLite database.", featured: ["artifacts", "formats", "sql"] },
};

interface Counts { artifacts: number; answers: number }

function useCounts(): Counts | undefined {
  const boot = shardApplies.value ? bootstrap.value : null;
  const l = legacy.value;
  const sql = useAsync<Counts>(boot || !l?.backend() ? null : "summary-counts", async (live) => {
    const t = l!.tables();
    const n = async (table: string) => (t.has(table) ? Number((await query(`SELECT count(*) AS n FROM ${table}`, [], live))[0]?.n || 0) : 0);
    const [artifacts, answers] = await Promise.all([n("artifacts"), n("answers")]);
    return { artifacts, answers };
  });
  if (boot) {
    const rows = (t: string) => boot.objects.find((o) => o.name === t)?.rows ?? 0;
    return { artifacts: rows("artifacts"), answers: rows("answers") };
  }
  return sql.data;
}

function useLocalProject() {
  const boot = shardApplies.value ? bootstrap.value : null;
  const l = legacy.value;
  const sql = useAsync<Record<string, unknown>[]>(boot || !l?.backend() ? null : "summary-projects", (live) =>
    l!.tables().has("projects") ? query("SELECT * FROM projects ORDER BY origin DESC, name LIMIT 50", [], live) : Promise.resolve([]));
  const projects = boot ? boot.projects : sql.data;
  return { projects, local: projects?.find((p) => p.origin === "local") };
}

function VerdictBar({ holds, fails, open }: { holds: number; fails: number; open: number }) {
  const total = holds + fails + open || 1;
  const pct = (n: number) => `${(100 * n) / total}%`;
  return (
    <div class="verdict">
      <div class="verdict-bar" role="img" aria-label={`${holds} hold, ${fails} fail, ${open} unknown`}>
        <span class="v-holds" style={{ width: pct(holds) }} />
        <span class="v-fails" style={{ width: pct(fails) }} />
        <span class="v-open" style={{ width: pct(open) }} />
      </div>
      <div class="verdict-legend" title="The verdict of each active problem's summary status (holds, fails, or neither yet)">
        <span class="lg"><i class="dot v-holds" />holds <b>{num(holds)}</b> <span class="muted">{((100 * holds) / total).toFixed(1)}%</span></span>
        <span class="lg"><i class="dot v-fails" />fails <b>{num(fails)}</b></span>
        <span class="lg"><i class="dot v-open" />unknown <b>{num(open)}</b></span>
      </div>
    </div>
  );
}

function OpenProblems({ list }: { list: ProblemEntry[] }) {
  const [q, setQ] = useState("");
  const [off, setOff] = useState(0);
  const titles = useAsync<Map<string, string | null>>(list.length ? `open-titles:${list.length}:${list[0]?.name}` : null, () => titlesOf(list));
  const t = titles.data;
  const needle = q.trim().toLowerCase();
  const filtered = useMemo(() => (!needle ? list : list.filter((e) => e.name.toLowerCase().includes(needle) || (t?.get(e.name) || "").toLowerCase().includes(needle))), [list, needle, t]);
  const start = Math.min(off, Math.max(0, Math.floor((filtered.length - 1) / OPEN_PAGE) * OPEN_PAGE));
  const page = filtered.slice(start, start + OPEN_PAGE);
  const count = !page.length ? `0 of ${list.length} open problems match`
    : needle ? `showing ${start + 1}–${start + page.length} of ${filtered.length} matching (${list.length} total open)`
      : `showing ${start + 1}–${start + page.length} of ${list.length} open problems`;
  return (
    <>
      <div class="toolbar open-search-controls" role="search" aria-label="Search active open problems">
        <label class="search-field">
          <Search size={14} />
          <span class="sr-only">Search open problems</span>
          <input type="search" id="open-search" placeholder="Filter open problems by name or title…" autocomplete="off" value={q}
            onInput={(e) => { setQ((e.target as HTMLInputElement).value); setOff(0); }} />
        </label>
        <span id="open-count" class="muted pager-count" aria-live="polite">{count}</span>
        <div class="pager-btns">
          <button type="button" class="btn btn-ghost" id="open-prev" disabled={start === 0} onClick={() => setOff(Math.max(0, start - OPEN_PAGE))}>← previous</button>
          <button type="button" class="btn btn-ghost" id="open-next" disabled={start + OPEN_PAGE >= filtered.length} onClick={() => setOff(start + OPEN_PAGE)}>next →</button>
        </div>
      </div>
      <div id="open-results">
        {!page.length ? <div class="empty">No open problem matches “{q}”.</div> : (
          <div class="tablebox">
            <table class="summary-problems">
              <thead><tr><th class="nw">status</th><th>problem</th><th>title</th></tr></thead>
              <tbody>{page.map((e) => (
                <tr key={e.name}><td class="nw"><StatusBadge row={e.row} /></td><td class="ident"><a href={`#/problem/${encodeURIComponent(e.name)}`}><Ident text={e.name} /></a></td><td class="wrap">{t?.get(e.name) || ""}</td></tr>
              ))}</tbody>
            </table>
          </div>
        )}
      </div>
    </>
  );
}

function ProblemTable({ list, limit }: { list: ProblemEntry[]; limit: number }) {
  const shown = list.slice(0, limit);
  const titles = useAsync<Map<string, string | null>>(shown.length ? `titles:${shown.length}:${shown[0].name}` : null, () => titlesOf(shown));
  if (!shown.length) return <div class="empty">None.</div>;
  return (
    <>
      <div class="tablebox">
        <table class="summary-problems">
          <thead><tr><th class="nw">status</th><th>problem</th><th>title</th></tr></thead>
          <tbody>{shown.map((e) => (
            <tr key={e.name}><td class="nw"><StatusBadge row={e.row} /></td><td class="ident"><a href={`#/problem/${encodeURIComponent(e.name)}`}><Ident text={e.name} /></a></td><td class="wrap">{titles.data?.get(e.name) || ""}</td></tr>
          ))}</tbody>
        </table>
      </div>
      {list.length > limit && <p class="muted small">The first {limit} of {num(list.length)}.</p>}
    </>
  );
}

// The map of the project's areas: every featured view the runtime registers (as the runtime's own
// index did), whether or not its collection has records yet; the sidebar lists only those that do.
function ExploreCards() {
  const listed = new Set(navGroups.value.flatMap((g) => g.items.map((i) => i.id)));
  const l = legacy.value;
  const shown = GROUPS.map((g) => {
    const f = FEATURED[g.key];
    const items = (f?.featured || []).map((id) => g.items.find((i) => i.id === id))
      .filter((i): i is (typeof g.items)[number] => !!i && (!l || l.views.has(i.id) || NATIVE_IDS.has(i.id)));
    return { g, f, items };
  }).filter((x) => x.items.length && !corpusOnly.value);
  return (
    <section class="explore-index" aria-label="Explore the project">
      {shown.map(({ g, f, items }) => (
        <section key={g.key} class="explore-card">
          <h3>{g.title}</h3>
          <p>{f.description}</p>
          <ul>{items.map((i) => {
            const empty = !listed.has(i.id);
            return <li key={i.id}><a href={`#/${i.id}`} class={empty ? "empty-view" : undefined}
              title={empty ? `${i.hint} (no records in this database)` : i.hint}>{i.title}<ArrowRight size={13} /></a></li>;
          })}</ul>
        </section>
      ))}
    </section>
  );
}

/** A database with no problems: the views that have its records. */
function InThisDatabase() {
  const items = navGroups.value.flatMap((g) => g.items).filter((i) => i.id !== "summary");
  if (!items.length) return null;
  return (
    <section class="section" aria-label="In this database">
      <h2>In this database</h2>
      <p class="muted">This database records no problems; these views have its data.</p>
      <div class="att">
        {items.map((i) => (
          <a key={i.id} class="card k-open" href={`#/${i.id}`} title={i.hint}>
            <b class="card-title">{i.title}</b>{i.hint}<ArrowRight size={14} class="card-go" />
          </a>
        ))}
      </div>
    </section>
  );
}

function Details({ local }: { local: Record<string, unknown> | undefined }) {
  const l = legacy.value;
  const [open, setOpen] = useState(false);
  const html = useAsync<string>(open && l?.backend() ? "summary-details" : null, async () => {
    const f = (window as unknown as { summaryDetails?: (local: unknown, proj: unknown, list: unknown) => Promise<string> }).summaryDetails;
    const idx = await l!.problemIndex();
    const proj = l!.tables().has("projects") ? await query("SELECT * FROM projects ORDER BY origin DESC, name LIMIT 50") : [];
    return f ? f(local ?? null, proj, idx.list.filter((e) => e.kind !== "group")) : "";
  });
  return (
    <details id="sumdetails" class="disclosure" onToggle={(e) => setOpen((e.target as HTMLDetailsElement).open)}>
      <summary><b>Counts, verdicts, groups and metadata</b></summary>
      <div id="sumdetailsbody" class="disclosure-body">
        {html.data ? <LegacyHtml html={html.data} /> : html.error ? <p class="err">{String((html.error as Error).message || html.error)}</p> : <p class="muted">reading…</p>}
      </div>
    </details>
  );
}

function Summary({ ready }: NativeProps) {
  const { local } = useLocalProject();
  const idx = useProblemIndex();
  const counts = useCounts();
  const data = idx.data;
  const groupsCount = data ? data.list.length - data.list.filter((e) => e.kind !== "group").length : 0;
  const model = useMemo(() => {
    if (!data) return null;
    const problems = data.list.filter((e) => e.kind !== "group");
    const by: Record<string, ProblemEntry[]> = { contrary: [], open: [], weaker: [], stronger: [] };
    const excluded: Record<string, ProblemEntry[]> = { deprecated: [], "expected-open": [] };
    let holds = 0, fails = 0, open = 0;
    for (const e of problems) {
      if (e.st.attention.list) by[e.st.attention.list].push(e);
      else if (e.st.attention.excluded) excluded[e.st.attention.excluded].push(e);
      if (!e.st.deprecated) {
        if (e.row.verdict === "holds") holds++;
        else if (e.row.verdict === "fails") fails++;
        else open++;
      }
    }
    for (const k of Object.keys(by)) by[k].sort((a, b) => (a.arity === 0 ? 0 : 1) - (b.arity === 0 ? 0 : 1) || (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
    return { problems, by, excluded, holds, fails, open, active: problems.length - excluded.deprecated.length };
  }, [data]);

  const failed = idx.error;
  const ok = (!!model && !!counts) || !!failed;
  useEffect(() => { if (ok) ready(shardApplies.value ? "data" : "sql"); }, [ok, ready]);
  if (failed) return <p class="err">{errorText(failed)}</p>;
  if (!model || !counts) return <RouteSkeleton />;

  const name = (local?.name as string) || PROJECT_META?.name || "Project index";
  const description = ((local?.description as string) || PROJECT_META?.description || "").trim();
  const repo = SOURCE;
  const ghDocs = repo && /^https:\/\/github\.com\/hiloopai\/silmaril-lean$/i.test(repo.repo) ? `${repo.repo}/blob/${repo.rev}/docs/projects/README.md` : null;
  const docs = PROJECT_META?.docsIndex;
  const root = local?.root as string | undefined;
  const rootEntry = root ? data!.byName.get(root) : undefined;
  const { by, excluded } = model;
  const closedOpen = by.open.filter((e) => e.arity === 0).length;
  const ex = Object.entries(excluded).filter(([, l]) => l.length);
  return (
    <div class="page summary">
      <section class="index-intro hero">
        <div class="index-intro-head">
          <h2>{name}</h2>
        </div>
        {description && <p class="project-description lede">{description}</p>}
        <div class="hero-links">
          {docs ? (
            <p class="index-docs">
              <a class="btn" href={`#/docs/${docs.split("/").map(encodeURIComponent).join("/")}`}><BookOpen size={14} />Project documentation</a>
              {ghDocs && <a class="btn btn-ghost" href={ghDocs} target="_blank" rel="noopener noreferrer">on GitHub<ExternalLink size={13} /></a>}
            </p>
          ) : ghDocs ? <p class="index-docs"><a class="btn" href={ghDocs}>Project documentation</a></p> : null}
          {root && (
            <p class="index-root">
              <span class="muted">Root</span> <a class="mono" href={`#/problem/${encodeURIComponent(root)}`}>{root}</a> {rootEntry && <StatusBadge row={rootEntry.row} />}
            </p>
          )}
        </div>
      </section>

      {data!.tooLarge ? <p class="muted">{num(data!.tooLarge)} problems: too many to classify here; use the problem list and SQL.</p> : null}

      {(model.problems.length || counts.artifacts || counts.answers || data!.tooLarge) ? (
        <section class="project-facts" aria-label="Project statistics">
          <dl class="facts-strip">
            <div class="fact-item">
              <dt>{data!.tooLarge ? "Problems" : "Active problems"}</dt>
              <dd><b>{num(data!.tooLarge || model.active)}</b> <span class="muted">{data!.tooLarge ? "use Problems & SQL (above index limit)" : `${num(model.holds)} hold · ${num(model.fails)} fail · ${num(model.open)} unknown`}</span></dd>
            </div>
            <div class="fact-item">
              <dt>Solutions / answers</dt>
              <dd><b>{num(counts.answers)}</b> <span class="muted">{groupsCount ? `${num(groupsCount)} problem group${groupsCount === 1 ? "" : "s"}` : "recorded theorems"}</span></dd>
            </div>
            <div class="fact-item">
              <dt>Artifacts</dt>
              <dd><b>{num(counts.artifacts)}</b> <span class="muted">{excluded.deprecated.length ? `${excluded.deprecated.length} deprecated excluded` : "registered blobs"}</span></dd>
            </div>
          </dl>
          {model.active > 0 && <VerdictBar holds={model.holds} fails={model.fails} open={model.open} />}
        </section>
      ) : null}

      {model.problems.length > 0 && (
        <Section id="attention" title="Needs attention" actions={<a href="#/statuses" class="link-quiet">What the codes mean</a>}>
          <p class="muted">{num(model.active)} active problem{model.active === 1 ? "" : "s"}. Open problems and problems whose statuses differ from what was expected.</p>
          <div class="att">
            {ATTENTION.map((a) => (
              <a key={a.key} class={`card k-${a.key}${by[a.key].length ? " nonzero" : ""}`} href={browseHref("", { attention: a.key })} title={a.text}>
                <b>{by[a.key].length}</b>{a.title}<ArrowRight size={14} class="card-go" />
              </a>
            ))}
            {excluded["expected-open"].length > 0 && (
              <a class="card k-excluded" href={browseHref("", { excluded: "expected-open" })} title={EXCLUDED["expected-open"].text}>
                <b>{excluded["expected-open"].length}</b>{EXCLUDED["expected-open"].title}
              </a>
            )}
          </div>
        </Section>
      )}

      {model.problems.length === 0 && !data!.tooLarge && <InThisDatabase />}
      <div class={`summary-grid${model.problems.length === 0 ? " solo" : ""}`}>
        <div class="summary-main">
          {ATTENTION.map((a) => {
            const l = by[a.key];
            if (!l.length) return null;
            if (a.key === "open") {
              return (
                <section class="section" key={a.key}>
                  <h3 id="att-open">{a.title} <span class="count">{num(l.length)}</span> <span class="muted small">{closedOpen} without parameters, {l.length - closedOpen} with</span></h3>
                  <p class="muted">{a.text}. <a href={browseHref("", { attention: "open" })}>Browse by namespace</a></p>
                  <OpenProblems list={l} />
                </section>
              );
            }
            return (
              <section class="section" key={a.key}>
                <h3 id={`att-${a.key}`}>{a.title} <span class="count">{num(l.length)}</span></h3>
                <p class="muted">{a.text}. <a href={browseHref("", { attention: a.key })}>Browse by namespace</a></p>
                <ProblemTable list={l} limit={100} />
              </section>
            );
          })}
          {ex.length > 0 && (
            <div class="excluded-routes">
              <p class="muted">Excluded from active lists:{" "}
                {ex.map(([k, l], i) => (
                  <span key={k}>{i > 0 && " · "}<a class="excluded-link" data-excluded={k} href={browseHref("", { excluded: k })}><b>{l.length}</b> {EXCLUDED[k].title.toLowerCase()}</a> — {EXCLUDED[k].text}</span>
                ))}
              </p>
            </div>
          )}
        </div>
        <aside class="summary-side">
          <ExploreCards />
        </aside>
      </div>
      <Details local={local} />
    </div>
  );
}

registerNative({ id: "summary", component: Summary });
export { S };
