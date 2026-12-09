// A problem's page. Its head (where it is, its name, status and title, and what the status means)
// is drawn at once from explore-data/; the rest of the page (markings, evidence, judgement,
// answers with their axioms, statuses, edges) is the runtime's and streams in below it. Without
// explore-data/ for this database the runtime's own page is shown.
import { useEffect, useLayoutEffect } from "preact/hooks";
import { errorText, shardApplies, useAsync } from "../data/hooks";
import { legacy } from "../data/runtime";
import { problemShard, type ProblemEntry } from "../data/shards";
import { S } from "../lib/status";
import { registerNative, type NativeProps } from "../shell/outlet";
import { StatusBadge } from "../ui/badge";
import { Line } from "../ui/skeleton";
import { LegacyHtml } from "./legacy-html";

/** `details.js statusSentence`: the status in words. */
function StatusSentence({ e }: { e: ProblemEntry }) {
  const st = e.st;
  const d = S.DISPLAY_CODES[st.code];
  const arity = st.arity == null ? "" : st.arity === 0 ? "It has no parameters." : `It has ${st.arity} parameter${st.arity === 1 ? "" : "s"}.`;
  return (
    <p class="status-sentence">
      <b>{st.code}</b> ({d ? d.name : st.code}): {d ? d.text : ""}. {arity}
      {st.expect ? <>{" "}Expected: <b>{st.expectCode}</b>{st.expectCode !== st.expect && <> <span class="muted">(stored {st.expect})</span></>} — {st.pending ? "less information than expected: nothing is established yet" : S.OUTCOMES[st.outcome].label}.</>
        : e.kind !== "group" ? " No expected status is recorded." : null}
      {st.vacuous && " The statuses hold vacuously: THM and UNS together mean the argument carrier is empty."}
      {st.deprecated && <> Deprecated{st.deprecated === "self" ? "" : ` through its ${st.deprecated}`}: left out of the attention lists.</>}
      {st.expectedOpen && <> Expected to stay open for a metatheoretic reason (<b>{st.expectedOpen.reason}</b>){st.expectedOpen.note ? ": " + st.expectedOpen.note : ""}; left out of the attention lists while open.</>}
      {" "}<a href="#/statuses">What the codes mean</a>.
    </p>
  );
}

function BodySkeleton() {
  return (
    <div class="body-skeleton" aria-busy="true" aria-label="Loading the rest of the page">
      {[0, 1, 2].map((i) => <div key={i} class="section"><Line w={160} h={14} /><Line w="70%" /><Line w="45%" /></div>)}
    </div>
  );
}

const entryOf = (name: string) => (shardApplies.value ? problemShard.value?.byName.get(name) : undefined);

function ProblemPage({ route, ready, paint }: NativeProps) {
  const name = route.arg;
  const e = entryOf(name)!;
  const l = legacy.value;
  const body = useAsync<string>(l?.backend() ? `problem-body:${name}` : null, () => l!.problemBody(name));
  useLayoutEffect(() => { paint("data"); }, [name, paint]);
  useEffect(() => { if (body.data !== undefined || body.error) ready(body.data !== undefined ? "sql" : "sql"); }, [body.data, body.error, ready]);
  const parts = S.splitName(name);
  return (
    <div class="problem-page">
      <nav class="crumbs" aria-label="namespace">
        <a href="#/browse/">all</a>
        {parts.slice(0, -1).map((part, i) => <span key={i}> . <a href={`#/browse/${encodeURIComponent(parts.slice(0, i + 1).join("."))}`}><code>{part}</code></a></span>)}
      </nav>
      <h2>{e.kind === "group" ? "Group" : "Problem"} <code>{name}</code> <StatusBadge row={e.row} /></h2>
      {e.title && <p>{e.title}</p>}
      <StatusSentence e={e} />
      <p class="muted"><a href={`#/graph/${encodeURIComponent(name)}`}>show in graph</a></p>
      {body.data !== undefined ? <LegacyHtml html={body.data} /> : body.error ? <p class="err">{errorText(body.error)}</p> : <BodySkeleton />}
    </div>
  );
}

registerNative({ id: "problem", component: ProblemPage, when: (r) => !!entryOf(r.arg) });
