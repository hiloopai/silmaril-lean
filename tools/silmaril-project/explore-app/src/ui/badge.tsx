// Status badges: the markup of the runtime's `statusBadge` (ui.js), so a badge reads the same in
// every view: one displayed code, a chip only when the status differs from the expectation, and
// the full explanation in the title and the accessible label.
import { statusInfo, type StatusRow } from "../lib/status";

export function StatusBadge({ row, chip = true }: { row: StatusRow | null | undefined; chip?: boolean }) {
  const i = statusInfo(row);
  if (!i) return null;
  const cls = ["st", i.cls ? "st-" + i.cls : "", i.dep ? "st-dep" : "", i.open ? "st-open" : ""].filter(Boolean).join(" ");
  let x = null;
  if (chip && (i.expect || i.outcome === "error")) {
    if (i.outcome === "error") x = <span class="st-x st-x-bad">error</span>;
    else if (i.outcome === "contrary") x = <span class="st-x st-x-bad" title={`contrary to the expected ${i.expectCode}`}>≠ {i.expectCode}</span>;
    else if (i.outcome === "weaker") x = <span class="st-x st-x-less" title="less information than expected">expected {i.expectCode}</span>;
    else if (i.outcome === "stronger") x = <span class="st-x st-x-more" title={`more information than expected (expected ${i.expectCode})`}>+ over {i.expectCode}</span>;
  }
  return (
    <span class="st-wrap">
      <span class={cls} data-code={i.stored} data-display={i.code} data-outcome={i.outcome} role="img" aria-label={i.title} title={i.title}>{i.code}</span>
      {x}
      {i.expectedOpen && <span class="st-x" title={`expected to stay open: ${i.expectedOpen.reason}`}>{i.expectedOpen.reason}</span>}
    </span>
  );
}

/** A plain displayed code, for legends and counts. */
export function Code({ code, n, href, title }: { code: string; n?: number; href?: string; title?: string }) {
  const inner = <span class="st" title={title}>{code}{n != null ? <> <b class="st-n">{n.toLocaleString("en-US")}</b></> : null}</span>;
  return href ? <a class="st-link" href={href} title={title}>{inner}</a> : inner;
}
