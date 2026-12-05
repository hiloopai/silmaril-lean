// What the displayed status codes mean, with how many problems have each (linking the browser).
import { useEffect, useMemo } from "preact/hooks";
import { errorText, shardApplies, useProblemIndex } from "../data/hooks";
import { S } from "../lib/status";
import { registerNative, type NativeProps } from "../shell/outlet";
import { StatusBadge } from "../ui/badge";
import { RouteSkeleton } from "../ui/skeleton";
import { browseHref } from "./Summary";

const SZS = "https://szs.tptp.org/success";

function Statuses({ ready }: NativeProps) {
  const idx = useProblemIndex();
  const counts = useMemo(() => {
    const m = new Map<string, number>();
    for (const e of idx.data?.list || []) if (e.kind !== "group") m.set(e.st.code, (m.get(e.st.code) || 0) + 1);
    return m;
  }, [idx.data]);
  useEffect(() => { if (idx.data || idx.error) ready(shardApplies.value ? "data" : "sql"); }, [!!idx.data, !!idx.error, ready]);
  if (idx.error) return <p class="err">{errorText(idx.error)}</p>;
  if (!idx.data) return <RouteSkeleton />;
  const row = (c: string) => {
    const d = S.DISPLAY_CODES[c];
    const n = counts.get(c);
    return (
      <div class="gl-row" key={c}>
        <dt><span class="st">{c}</span></dt>
        <dd><b>{d.name}</b>: {d.text}{n ? <> · <a href={browseHref("", { status: c })}>{n.toLocaleString("en-US")} problem{n === 1 ? "" : "s"}</a></> : null}</dd>
      </div>
    );
  };
  return (
    <div class="page statuses">
      <div class="page-head">
        <p class="eyebrow">// reference</p>
        <h2>What the status codes mean</h2>
        <p class="lede muted">The database stores SZS codes (<a href={SZS} target="_blank" rel="noopener noreferrer">SZS ontology</a>). The code shown depends on whether a problem has parameters.</p>
      </div>
      <div class="grid-2">
        <div class="card pad">
          <h3>Without parameters</h3><dl class="glossary">{["THM", "CTH"].map(row)}</dl>
          <h3>With parameters</h3><dl class="glossary">{["TAU", "UNS", "SAT", "CSA", "NOC"].map(row)}</dl>
          <h3>Either</h3><dl class="glossary">{["OPN", "UNK"].map(row)}</dl>
        </div>
        <div class="card pad">
          <h3>Compared with the expected status</h3>
          <dl class="glossary">
            <div class="gl-row"><dt><StatusBadge row={{ summary: "UNS", arity: 1, expect: "THM" } as never} /></dt><dd><b>{S.OUTCOMES.contrary.label}</b>: {S.OUTCOMES.contrary.text}</dd></div>
            <div class="gl-row"><dt><StatusBadge row={{ summary: "CSA", arity: 1, expect: "UNS" } as never} /></dt><dd><b>{S.OUTCOMES.weaker.label}</b>: {S.OUTCOMES.weaker.text}</dd></div>
            <div class="gl-row"><dt><StatusBadge row={{ summary: "THM", arity: 1, expect: "SAT" } as never} /></dt><dd><b>{S.OUTCOMES.stronger.label}</b>: {S.OUTCOMES.stronger.text}</dd></div>
            <div class="gl-row"><dt><StatusBadge row={{ summary: "THM", arity: 1, expect: "THM" } as never} /></dt><dd><b>{S.OUTCOMES.match.label}</b> (or nothing expected): no mark</dd></div>
          </dl>
          <p class="muted small">Stored THM is TAU for a problem with parameters; stored UNS or CSA of a problem without parameters is CTH. A badge's title lists the stored codes. An expectation is compared by what the statuses entail, assuming an inhabited argument carrier unless THM and UNS together show it empty.</p>
        </div>
      </div>
    </div>
  );
}

registerNative({ id: "statuses", component: Statuses });
