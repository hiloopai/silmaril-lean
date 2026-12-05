// Small formatting helpers shared by the shell and the views.

const nf = new Intl.NumberFormat("en-US");
export const num = (n: number | null | undefined) => (n == null || !Number.isFinite(n) ? "—" : nf.format(n));

export function bytes(n: number | null | undefined): string {
  if (n == null || !Number.isFinite(n)) return "—";
  if (n < 1000) return `${n} B`;
  if (n < 1e6) return `${(n / 1e3).toFixed(1)} kB`;
  if (n < 1e9) return `${(n / 1e6).toFixed(n < 1e7 ? 2 : 1)} MB`;
  return `${(n / 1e9).toFixed(2)} GB`;
}

export const plural = (n: number, one: string, many = one + "s") => `${num(n)} ${n === 1 ? one : many}`;

export function ms(n: number): string {
  if (n < 1) return "<1 ms";
  if (n < 1000) return `${Math.round(n)} ms`;
  return `${(n / 1000).toFixed(2)} s`;
}

/** Whether a string looks like a long identifier worth shortening in the middle (CIDs, digests). */
export const isLongId = (s: string) => s.length > 28 && /^(?:baf[a-z2-7]{20,}|[0-9a-f]{32,}|sha256[:-][0-9a-f]{16,})$/i.test(s);

export function middle(s: string, keep = 10): string {
  return s.length <= keep * 2 + 1 ? s : `${s.slice(0, keep)}…${s.slice(-keep)}`;
}

export const hrefOf = (kind: string, key: string) => `#/${kind}/${encodeURIComponent(key)}`;

export function copyText(text: string): Promise<boolean> {
  if (navigator.clipboard?.writeText) return navigator.clipboard.writeText(text).then(() => true, () => fallbackCopy(text));
  return Promise.resolve(fallbackCopy(text));
}
function fallbackCopy(text: string): boolean {
  const ta = document.createElement("textarea");
  ta.value = text;
  ta.setAttribute("readonly", "");
  ta.style.cssText = "position:fixed;top:-1000px;opacity:0";
  document.body.appendChild(ta);
  ta.select();
  let ok = false;
  try { ok = document.execCommand("copy"); } catch { ok = false; }
  ta.remove();
  return ok;
}
