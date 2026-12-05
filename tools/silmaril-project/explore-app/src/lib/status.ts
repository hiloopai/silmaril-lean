// The status semantics (explore/status.js): one source for the shell, the view runtime and the
// Node unit tests. The file is a plain script that defines `StatusSemantics`; it is bundled here
// as text and evaluated once, so the shell's badges and attention lists are the runtime's own.
import source from "../../../src/project/explore/status.js?raw";

export interface StatusRow {
  summary: string;
  verdict: string;
  expect: string | null;
  arity: number | null;
  established: string[] | null;
  deprecated: string | null;
  finding: string | null;
  expectedOpen: { reason: string; note: string | null } | null;
}

export interface ProblemStatus {
  code: string;
  stored: string;
  codes: string[];
  arity: number | null;
  closed: boolean;
  open: boolean;
  outcome: "error" | "contrary" | "weaker" | "stronger" | "match" | "none";
  pending: boolean;
  expect: string | null;
  expectCode: string | null;
  vacuous: boolean;
  conflict: boolean;
  deprecated: string | null;
  expectedOpen: { reason: string; note: string | null } | null;
  finding: string | null;
  attention: { list: string | null; excluded?: string };
}

export interface NamespaceNode {
  name: string;
  path: string;
  children: Map<string, NamespaceNode>;
  items: string[];
}

interface Semantics {
  DISPLAY_CODES: Record<string, { name: string; params: boolean | null; text: string }>;
  DISPLAY_ORDER: string[];
  OUTCOMES: Record<string, { label: string; text: string }>;
  OUTCOME_ORDER: string[];
  problemStatus(row: StatusRow): ProblemStatus;
  statusExplanation(st: ProblemStatus): string;
  namespaceTree(names: string[]): NamespaceNode;
  namespaceNode(root: NamespaceNode, path: string): NamespaceNode | null;
  namespaceItems(node: NamespaceNode): string[];
  splitName(n: string): string[];
  matchesFilter(st: ProblemStatus, f: { codes?: Set<string>; outcomes?: Set<string>; attention?: boolean; hideExcluded?: boolean }): boolean;
}

export const S: Semantics = new Function(`${source}\nreturn StatusSemantics;`)();

/** The displayed code of a stored code without context (`contingent` reads NOC). */
export const statusCode = (code: string) => (code === "contingent" ? "NOC" : code);

const LEGACY_OUTCOME: Record<string, string> = { match: "match", stronger: "match", contrary: "mismatch", weaker: "pending", none: "none", error: "error" };

export interface StatusInfo extends ProblemStatus {
  legacy: string;
  cls: string;
  dep: boolean;
  title: string;
}

/** `ui.js statusInfo`: the status with its badge class and explanation. */
export function statusInfo(row: StatusRow | null | undefined): StatusInfo | null {
  if (!row || !row.summary) return null;
  const st = S.problemStatus(row);
  const cls = st.outcome === "contrary" || st.outcome === "error" ? "bad" : st.outcome === "weaker" ? "less" : st.outcome === "stronger" ? "more" : "";
  const legacy = st.outcome === "match" && (st.expect === "OPN" || st.expect === "UNK") ? "none" : LEGACY_OUTCOME[st.outcome];
  return Object.assign(st, { legacy, cls, dep: !!st.deprecated, title: S.statusExplanation(st) });
}
