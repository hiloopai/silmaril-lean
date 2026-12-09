// ---------- SQLELF tables: what the exported evidence says about a row or an outcome ----------
// Pure functions, no DOM: the page bundles this file (explore.rs) and the Node tests load it
// (tests/explore/sqlelf_status.test.mjs). The ELF tab's SQLELF view (views/elf.js) reads
// `sqlelf-pages` data (tools/sqlelf-pages) through these functions only.
//
// A page has an `outcome` (invalid, unsupported, overflow, or a table of rows), `rows` (rowid,
// cells, the declarations of the theorems about that rowid) and `theorems`. Each theorem
// has a `relation` ("proves" or "refutes"), a `claim` (a summary, or a rowid and cells) read
// from its statement by sqlelf-pages, and its `axioms`.
//
// Marks. A theorem bears on a row only when its claim names the row's rowid and exactly its
// cells, and on the outcome only when its claim is exactly the outcome. Of those theorems:
//   proved   ✓  a checked proof whose axioms are all standard (policy.toml), with no other theorem
//               refuting the same claim;
//   refuted  ✗  a checked proof of the claim's negation with standard axioms only, and no other
//               theorem proving the same claim;
//   warning  ⚠  only proofs or refutations that use an axiom outside the standard profile, or an
//               unaudited axiom list, or proofs and refutations of the same claim (a conflict);
//   none        no checked theorem bears on it. A row computed by the projection but not stated by any
//               theorem stays unmarked. A generic conditional theorem marks nothing.
// A runtime error or missing evidence is never a refutation.
const SqlelfStatus = (() => {
  const MARKS = Object.freeze({
    proved: { symbol: "✓", label: "Proved", text: "a kernel-checked theorem states exactly this, with standard axioms only" },
    refuted: { symbol: "✗", label: "Refuted", text: "a kernel-checked theorem proves the negation of exactly this claim, with standard axioms only" },
    warning: { symbol: "⚠", label: "Warning", text: "the only theorems use axioms outside the standard profile, are unaudited, or conflict" },
    none: { symbol: "", label: "Not checked", text: "no theorem states this" },
  });
  const OUTCOMES = Object.freeze({
    invalid: "invalid: the ELF parse rejects the bytes, so there is no table (not an empty table)",
    unsupported: "unsupported: the file parses, but its rows are outside the modeled profile, so there is no table",
    overflow: "overflow: a value has no SQLite INTEGER (2^63 or more), so there is no table",
    table: "a present table",
  });

  // Deep equality of JSON values (cells and outcomes), independent of key order.
  function same(a, b) {
    if (a === b) return true;
    if (typeof a !== typeof b || a === null || b === null || typeof a !== "object") return false;
    if (Array.isArray(a) !== Array.isArray(b)) return false;
    if (Array.isArray(a)) return a.length === b.length && a.every((x, i) => same(x, b[i]));
    const ka = Object.keys(a).sort(), kb = Object.keys(b).sort();
    return same(ka, kb) && ka.every((k) => same(a[k], b[k]));
  }

  // A theorem is clean when it is checked and every recorded axiom is standard. A missing or
  // malformed axiom list is unaudited, never clean.
  function clean(t, isStandard) {
    return t.checked === true && Array.isArray(t.axioms) &&
      t.axioms.every((a) => typeof a === "string" && isStandard(a));
  }

  // The mark of a set of theorems about one claim.
  function classify(all, isStandard) {
    // A theorem the exporter does not record as checked is no evidence at all.
    const ts = all.filter((t) => t.checked === true);
    const proves = ts.filter((t) => t.relation === "proves");
    const refutes = ts.filter((t) => t.relation === "refutes");
    const cleanP = proves.filter((t) => clean(t, isStandard));
    const cleanR = refutes.filter((t) => clean(t, isStandard));
    const conflict = proves.length > 0 && refutes.length > 0;
    let mark = "none";
    if (conflict) mark = "warning";
    else if (cleanP.length) mark = "proved";
    else if (cleanR.length) mark = "refuted";
    else if (ts.length) mark = "warning";
    return { mark, conflict, theorems: ts, clean: mark === "proved" ? cleanP : mark === "refuted" ? cleanR : [] };
  }

  const byDecl = (page) => new Map((page.theorems || []).map((t) => [t.decl, t]));

  // The theorems about a row's rowid: those whose claim is exactly the row (`matching`), and those
  // about the same rowid with other cells (`other`), which do not mark the row.
  function rowTheorems(page, row) {
    const T = byDecl(page);
    const ts = (row.evidence || []).map((d) => T.get(d)).filter((t) => t && t.claim && t.claim.kind === "row" &&
      t.claim.rowid === row.rowid);
    return { matching: ts.filter((t) => same(t.claim.cells, row.cells)), other: ts.filter((t) => !same(t.claim.cells, row.cells)) };
  }

  function rowStatus(page, row, isStandard) {
    const { matching, other } = rowTheorems(page, row);
    return { ...classify(matching, isStandard), other };
  }

  function outcomeStatus(page, isStandard) {
    const T = byDecl(page);
    const ts = (page.outcomeEvidence || []).map((d) => T.get(d)).filter((t) => t && t.claim && t.claim.kind === "summary");
    const matching = ts.filter((t) => same(t.claim.outcome, page.outcome));
    return { ...classify(matching, isStandard), other: ts.filter((t) => !same(t.claim.outcome, page.outcome)) };
  }

  // One line describing an outcome. A table with zero rows is present; the other kinds have no
  // table at all.
  function outcomeText(o) {
    if (!o || !OUTCOMES[o.kind]) return "unknown outcome";
    if (o.kind === "table") return o.rows === 0 ? "a present table with zero rows (valid and empty)" : `a present table with ${o.rows} row${o.rows === 1 ? "" : "s"}`;
    if (o.kind === "overflow" && o.reason) {
      const r = o.reason;
      return OUTCOMES.overflow + (r.kind === "cell" ? ` (rowid ${r.rowid}, column ${r.column}, value ${r.value})` : ` (${r.count} rows)`);
    }
    return OUTCOMES[o.kind];
  }

  // The tooltip text of a mark.
  function describe(status, what) {
    const m = MARKS[status.mark];
    const lines = [`${m.label}: ${m.text}.`];
    if (status.conflict) lines.push("Conflict: theorems prove and refute the same claim.");
    for (const t of status.theorems) {
      const ax = Array.isArray(t.axioms) ? t.axioms.join(", ") || "none" : "unaudited";
      lines.push(`${t.relation === "refutes" ? "Refutes" : "Proves"} ${what}: ${t.decl} (axioms: ${ax})`);
    }
    if (!status.theorems.length) lines.push(`No theorem states ${what}.`);
    return lines.join("\n");
  }

  return Object.freeze({ MARKS, same, clean, classify, rowTheorems, rowStatus, outcomeStatus, outcomeText, describe });
})();
if (typeof module !== "undefined") module.exports = SqlelfStatus;
