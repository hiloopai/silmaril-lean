// Unit tests of the SQLELF row and outcome marks (src/project/explore/sqlelf_status.js). Every page
// here is SYNTHETIC: hand-made JSON in the shape sqlelf-pages writes, to exercise each status.
// None of these theorems exists in Lean. The real export is checked in a browser by sqlelf.mjs.
//
//   node --test tools/silmaril-project/tests/explore/sqlelf_status.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const S = createRequire(import.meta.url)(path.join(here, "../../src/project/explore/sqlelf_status.js"));
const STD = new Set(["propext", "Classical.choice", "Quot.sound"]);
const isStd = (a) => STD.has(a);

const cells = [{ class: "text", text: "a.elf" }, { class: "text", text: ".text" }, { class: "integer", value: "320" },
  { class: "integer", value: "14" }, { class: "text", text: "PROGBITS" }, { class: "blob", size: 1, hex: "c3" }];
const other = cells.map((c, i) => (i === 2 ? { class: "integer", value: "321" } : c));
const thm = (decl, patch = {}) => ({ decl, short: decl, relation: "proves", checked: true, axioms: [...STD],
  claim: { kind: "row", rowid: "3", cells }, file: "Synthetic.lean", line: 1, ...patch });
const page = (theorems, evidence = theorems.map((t) => t.decl), extra = {}) => ({
  outcome: { kind: "table", rows: 1, rowids: ["3"] }, outcomeEvidence: [],
  rows: [{ rowid: "3", cells, evidence }], theorems, ...extra });
const mark = (p) => S.rowStatus(p, p.rows[0], isStd).mark;

test("a checked proof of exactly the row with standard axioms is proved", () => {
  assert.equal(mark(page([thm("synthetic.row")])), "proved");
});

test("extra, sorry or unaudited axioms give a warning, never proved", () => {
  assert.equal(mark(page([thm("t", { axioms: ["propext", "Lean.ofReduceBool"] })])), "warning");
  assert.equal(mark(page([thm("t", { axioms: ["sorryAx"] })])), "warning");
  assert.equal(mark(page([thm("t", { axioms: undefined })])), "warning");
  assert.equal(mark(page([thm("t", { axioms: ["propext", 7] })])), "warning");
  // one clean proof is enough, even next to a proof with extra axioms
  assert.equal(mark(page([thm("a", { axioms: ["Lean.ofReduceBool"] }), thm("b")])), "proved");
});

test("a refutation of exactly the row is refuted; of other cells it does not mark the row", () => {
  assert.equal(mark(page([thm("t", { relation: "refutes" })])), "refuted");
  assert.equal(mark(page([thm("t", { relation: "refutes", axioms: ["Lean.ofReduceBool"] })])), "warning");
  const p = page([thm("t", { relation: "refutes", claim: { kind: "row", rowid: "3", cells: other } })]);
  const st = S.rowStatus(p, p.rows[0], isStd);
  assert.equal(st.mark, "none");
  assert.equal(st.other.length, 1);
});

test("a proof and a refutation of the same claim conflict", () => {
  const p = page([thm("p"), thm("r", { relation: "refutes" })]);
  const st = S.rowStatus(p, p.rows[0], isStd);
  assert.equal(st.mark, "warning");
  assert.equal(st.conflict, true);
  assert.match(S.describe(st, "rowid 3"), /Conflict/);
});

test("no evidence, unchecked evidence, or evidence about something else leaves the row unmarked", () => {
  assert.equal(mark(page([])), "none");
  assert.equal(mark(page([thm("t", { checked: false })])), "none");
  // other cells, another rowid, an outcome claim, or a theorem the row does not list
  assert.equal(mark(page([thm("t", { claim: { kind: "row", rowid: "3", cells: other } })])), "none");
  assert.equal(mark(page([thm("t", { claim: { kind: "row", rowid: "4", cells } })])), "none");
  assert.equal(mark(page([thm("t", { claim: { kind: "summary", outcome: { kind: "table", rows: 1, rowids: ["3"] } } })])), "none");
  assert.equal(mark(page([thm("t")], [])), "none");
  // a decl the page does not have (a runtime failure, a dropped theorem) is not evidence
  assert.equal(mark(page([], ["missing.decl"])), "none");
});

test("a generic conditional theorem in `meaning` marks nothing", () => {
  const p = page([], [], { meaning: [thm("Claims.cellsAt?_eq_some_section", { claim: undefined, relation: undefined })] });
  assert.equal(mark(p), "none");
});

test("cells compare as values, independent of key order", () => {
  const reordered = cells.map((c) => Object.fromEntries(Object.entries(c).reverse()));
  assert.equal(mark(page([thm("t", { claim: { kind: "row", rowid: "3", cells: reordered } })])), "proved");
});

test("outcomes stay distinct: invalid, unsupported, overflow, empty table, present table", () => {
  const texts = [
    { kind: "invalid" }, { kind: "unsupported" },
    { kind: "overflow", reason: { kind: "cell", row: 1, rowid: 2, column: "offset", value: "9223372036854775808" } },
    { kind: "table", rows: 0, rowids: [] }, { kind: "table", rows: 4, rowids: ["1", "2", "3", "4"] },
  ].map(S.outcomeText);
  assert.equal(new Set(texts).size, 5);
  assert.match(texts[0], /no table \(not an empty table\)/);
  assert.match(texts[2], /rowid 2, column offset, value 9223372036854775808/);
  assert.match(texts[3], /zero rows \(valid and empty\)/);
  assert.match(texts[4], /present table with 4 rows/);
});

test("an outcome is marked only by a claim of exactly that outcome", () => {
  const sum = (outcome, patch = {}) => thm("s", { claim: { kind: "summary", outcome }, ...patch });
  const empty = { kind: "table", rows: 0, rowids: [] };
  const mk = (o, t) => S.outcomeStatus({ outcome: o, outcomeEvidence: t.map((x) => x.decl), theorems: t, rows: [] }, isStd).mark;
  assert.equal(mk(empty, [sum(empty)]), "proved");
  assert.equal(mk({ kind: "invalid" }, [sum(empty)]), "none");           // an empty table is not invalid
  assert.equal(mk(empty, [sum({ kind: "invalid" })]), "none");
  assert.equal(mk({ kind: "invalid" }, [sum({ kind: "invalid" })]), "proved");
  assert.equal(mk({ kind: "invalid" }, []), "none");                     // no theorem: unmarked
  assert.equal(mk(empty, [sum(empty, { relation: "refutes" })]), "refuted");
});

test("tooltips name the deciding theorem and its axioms", () => {
  const p = page([thm("synthetic.row_3", { axioms: ["propext", "Lean.ofReduceBool"] })]);
  const d = S.describe(S.rowStatus(p, p.rows[0], isStd), "rowid 3");
  assert.match(d, /^Warning: /);
  assert.match(d, /Proves rowid 3: synthetic.row_3 \(axioms: propext, Lean.ofReduceBool\)/);
  assert.match(S.describe(S.rowStatus(page([]), page([]).rows[0], isStd), "rowid 3"), /No theorem states rowid 3/);
});

// FUTURE SEAM, SYNTHETIC FIXTURE. No such observation, theorem or bug exists, and sqlelf-pages does
// not export observations. It shows that the marks already separate two kinds of row. A model row
// carries the cells the Lean projection evaluates to. A candidate row would carry cells observed
// independently, from an upstream SQLELF run on the same hashed artifact and path. A checked
// refutation of exactly the candidate's cells marks the candidate ✗ and leaves the model row's ✓
// alone. The exporter would have to bind the candidate to its observation record (artifact SHA-256,
// path argument, tool versions, a digest of the record) before attaching evidence to it.
test("seam: a refuted upstream candidate is ✗ while the model row stays ✓ (synthetic)", () => {
  const model = { rowid: "3", cells, evidence: ["synthetic.model_row_3", "synthetic.candidate_row_3_refuted"] };
  const candidate = { rowid: "3", cells: other, evidence: ["synthetic.model_row_3", "synthetic.candidate_row_3_refuted"],
    observation: { source: "SYNTHETIC", sha256: "SYNTHETIC", path: "a.elf" } };
  const p = { outcome: { kind: "table", rows: 1, rowids: ["3"] }, outcomeEvidence: [], rows: [model], theorems: [
    thm("synthetic.model_row_3"),
    thm("synthetic.candidate_row_3_refuted", { relation: "refutes", claim: { kind: "row", rowid: "3", cells: other } })] };
  assert.equal(S.rowStatus(p, model, isStd).mark, "proved");
  assert.equal(S.rowStatus(p, model, isStd).other.length, 1);       // listed under the model row, not marking it
  assert.equal(S.rowStatus(p, candidate, isStd).mark, "refuted");   // the same function marks the candidate ✗
  // No refutation means an unmarked candidate. A runtime failure or a missing theorem is never ✗.
  assert.equal(S.rowStatus({ ...p, theorems: [thm("synthetic.model_row_3")] }, candidate, isStd).mark, "none");
});
