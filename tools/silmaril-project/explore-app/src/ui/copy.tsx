import { useState } from "preact/hooks";
import { copyText, isLongId, middle } from "../lib/format";
import { Check, Copy } from "./icons";

export function CopyButton({ text, label = "Copy", class: cls = "" }: { text: string; label?: string; class?: string }) {
  const [done, setDone] = useState(false);
  return (
    <button type="button" class={`icon-btn copy-btn ${cls}`} aria-label={`${label}: ${text.length > 80 ? text.slice(0, 80) + "…" : text}`}
      title={done ? "Copied" : label}
      onClick={(e) => {
        e.preventDefault();
        e.stopPropagation();
        void copyText(text).then((ok) => { if (ok) { setDone(true); setTimeout(() => setDone(false), 1200); } });
      }}>
      {done ? <Check size={13} /> : <Copy size={13} />}
    </button>
  );
}

/** A long identifier (CID, digest): shortened in the middle, the whole of it in the title and on copy. */
export function Id({ text, href }: { text: string; href?: string }) {
  const short = isLongId(text) ? middle(text, 10) : text;
  const body = <span class="id-text" title={text} data-full={text}>{short}</span>;
  return (
    <span class="id">
      {href ? <a href={href}>{body}</a> : body}
      <CopyButton text={text} />
    </span>
  );
}
