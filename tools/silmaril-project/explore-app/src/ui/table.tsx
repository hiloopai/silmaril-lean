// A data table: sticky header, numeric alignment, sortable columns (client-side, for rows in
// memory), a stable layout while the next page loads (the previous rows stay, dimmed), and an
// empty state that says what was searched.
import type { ComponentChildren, JSX } from "preact";
import { num } from "../lib/format";
import { ChevronDown, ChevronRight } from "./icons";

export interface Column<T> {
  key: string;
  label?: string;
  /** Cell content (default: the value as text). */
  cell?: (row: T) => ComponentChildren;
  /** Sort value (default: the raw value). */
  sort?: (row: T) => string | number | null;
  num?: boolean;
  nowrap?: boolean;
  width?: string;
  class?: string;
}

export interface Sort { key: string; dir: "asc" | "desc" }

export function DataTable<T>({
  rows, cols, rowKey, sort, onSort, id, class: cls = "", stale = false, empty, caption, onRowHover,
}: {
  rows: T[];
  cols: Column<T>[];
  rowKey: (row: T, i: number) => string;
  sort?: Sort | null;
  onSort?: (s: Sort) => void;
  id?: string;
  class?: string;
  stale?: boolean;
  empty?: ComponentChildren;
  caption?: string;
  onRowHover?: (row: T) => void;
}) {
  const head = (c: Column<T>) => {
    const label = c.label ?? c.key;
    const thCls = [c.num ? "num" : "", c.nowrap || c.key === "status" ? "nw" : "", c.class || ""].filter(Boolean).join(" ") || undefined;
    if (!onSort) return <th key={c.key} class={thCls} style={c.width ? { width: c.width } : undefined}>{label}</th>;
    const on = sort?.key === c.key;
    const next: Sort = { key: c.key, dir: on && sort?.dir === "asc" ? "desc" : "asc" };
    return (
      <th key={c.key} class={thCls} style={c.width ? { width: c.width } : undefined} aria-sort={on ? (sort!.dir === "asc" ? "ascending" : "descending") : "none"}>
        <button type="button" class={`th-sort${on ? " on" : ""}`} onClick={() => onSort(next)}>
          {label}
          <span class="sort-ind" aria-hidden="true">{on ? (sort!.dir === "asc" ? "▲" : "▼") : "↕"}</span>
        </button>
      </th>
    );
  };
  if (!rows.length) {
    return <div class="empty" role="status">{empty ?? "No rows."}</div>;
  }
  return (
    <div class={`tablebox ${stale ? "stale" : ""}`}>
      <table id={id} class={cls}>
        {caption && <caption class="sr-only">{caption}</caption>}
        <thead><tr>{cols.map(head)}</tr></thead>
        <tbody>
          {rows.map((r, i) => (
            <tr key={rowKey(r, i)} onPointerEnter={onRowHover ? () => onRowHover(r) : undefined}>
              {cols.map((c) => {
                const v = (r as Record<string, unknown>)[c.key];
                const tdCls = [c.num || typeof v === "number" ? "num" : "", c.nowrap || c.key === "status" ? "nw" : "", c.class || ""].filter(Boolean).join(" ") || undefined;
                return <td key={c.key} class={tdCls}>{c.cell ? c.cell(r) : cellText(v)}</td>;
              })}
            </tr>
          ))}
        </tbody>
      </table>
    </div>
  );
}

export function cellText(v: unknown): ComponentChildren {
  if (v === null || v === undefined) return <span class="null" title="NULL">—</span>;
  if (v instanceof Uint8Array) return <span class="muted">blob {num(v.length)} B</span>;
  if (typeof v === "number") return num(v);
  return String(v);
}

export function sortRows<T>(rows: T[], cols: Column<T>[], sort: Sort | null | undefined): T[] {
  if (!sort) return rows;
  const c = cols.find((x) => x.key === sort.key);
  if (!c) return rows;
  const val = c.sort || ((r: T) => (r as Record<string, unknown>)[c.key] as string | number | null);
  const dir = sort.dir === "asc" ? 1 : -1;
  return rows.slice().sort((a, b) => {
    const x = val(a), y = val(b);
    if (x == null && y == null) return 0;
    if (x == null) return 1;
    if (y == null) return -1;
    return (typeof x === "number" && typeof y === "number" ? x - y : String(x).localeCompare(String(y))) * dir;
  });
}

export function Pager({ offset, size, total, onPage, label, ids }: {
  offset: number; size: number; total: number | null; onPage: (o: number) => void; label?: string;
  ids?: { prev?: string; next?: string; count?: string };
}) {
  const end = total == null ? offset + size : Math.min(total, offset + size);
  const atEnd = total != null ? end >= total : false;
  return (
    <div class="pager" role="navigation" aria-label="Pages">
      <span class="pager-count" id={ids?.count} aria-live="polite">
        {total === 0 ? "No rows" : <>{label ?? "Rows"} <b>{num(offset + 1)}–{num(end)}</b>{total != null && <> of <b>{num(total)}</b></>}</>}
      </span>
      <div class="pager-btns">
        <button type="button" class="btn btn-ghost" id={ids?.prev} disabled={offset === 0} onClick={() => onPage(Math.max(0, offset - size))} aria-label="Previous page">
          <ChevronRight size={14} class="flip" /> Prev
        </button>
        <button type="button" class="btn btn-ghost" id={ids?.next} disabled={atEnd} onClick={() => onPage(offset + size)} aria-label="Next page">
          Next <ChevronRight size={14} />
        </button>
      </div>
    </div>
  );
}

export function Section({ title, id, children, actions, count }: { title: ComponentChildren; id?: string; children: ComponentChildren; actions?: ComponentChildren; count?: number | null }) {
  return (
    <section class="section" id={id}>
      <div class="section-head">
        <h2>{title}{count != null && <span class="count">{num(count)}</span>}</h2>
        {actions && <div class="section-actions">{actions}</div>}
      </div>
      {children}
    </section>
  );
}

export function Disclosure({ summary, children, open }: { summary: ComponentChildren; children: ComponentChildren; open?: boolean }) {
  return (
    <details class="disclosure" open={open}>
      <summary><ChevronDown size={14} class="disc-ind" />{summary}</summary>
      <div class="disclosure-body">{children}</div>
    </details>
  );
}

export type Html = JSX.Element;
