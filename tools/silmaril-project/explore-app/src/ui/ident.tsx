// A long identifier (a dotted Lean name, a path) that wraps between its segments: a soft break
// (<wbr>) after each `.`, `/`, `_` and `:`, so a narrow column breaks `ok.Long.Name` at its dots and
// never inside a segment (unless one segment alone is wider than the column). The text, its copy
// and its accessible name are unchanged.
import type { ComponentChildren } from "preact";

const BREAK_AFTER = /[./_:]/;

export function Ident({ text }: { text: string }) {
  const out: ComponentChildren[] = [];
  let from = 0;
  for (let i = 0; i < text.length - 1; i++) {
    if (!BREAK_AFTER.test(text[i])) continue;
    out.push(text.slice(from, i + 1), <wbr key={i} />);
    from = i + 1;
  }
  out.push(text.slice(from));
  return <>{out}</>;
}
