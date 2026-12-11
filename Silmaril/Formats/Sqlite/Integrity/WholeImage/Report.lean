module
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.TableOrder
public import Silmaril.Formats.Sqlite.Integrity.Report.Run

/-! Whole-image logical checks for interpreted ordinary rowid tables and
explicit ascending integer/NULL indexes. Ownership has already been checked. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.WholeImage

open BTree.Wire.Tree (Assembly Limits)
open Report (Issue Schema Budget TableData IndexData)

def indexKey? (idx : IndexDef) (e : BTree.Wire.Tree.Entry) : Option Key := do
  let .indexRecord raw := e | none
  let values ← Record.decode? .utf8 (Bytes.ofList raw)
  let key ← entryOf values.toList
  guard (key.length == idx.columns.length + 1 && key.getLast? != some ⊥)
  return key

/-- All index records, including interior ones, in traversal order. -/
def indexData? (a : Assembly) (idx : IndexDef) : Option IndexData :=
  if a.family != .index then none
  else match a.entries.mapM (indexKey? idx) with
    | none => none
    | some keys =>
      if adjacentOk (fun x y => decide (x < y)) keys then some ⟨idx, a.treeClaim, keys⟩
      else none

namespace IndexOrder

abbrev Pair := IndexDef × Assembly

def pairs (items : List (Object × Assembly)) : List Pair :=
  items.filterMap fun (obj, a) => obj.index?.map (·, a)

def select (owner : String) (indexes : List Pair) : List Pair :=
  indexes.filter fun (idx, _) => decide (SameName owner idx.table)

/-- Fresh schema loading prepends CREATE [UNIQUE] INDEX to pIndex.
Neither explicit form has the REPLACE conflict policy. -/
def link (owner : String) (prior : List Pair) (i : Pair) : List Pair :=
  if SameName owner i.1.table then i :: prior else prior

end IndexOrder

/-- Logical projection of rooted objects. The caller separately checks
catalog completeness, ownership and any declarations without storage. -/
def catalogItems {image : File.Image} {limits : Limits} (schema : Schema)
    (objects : List (Cell × ReadTree image limits)) : Except Stop (List (Object × Assembly)) := do
  let items ← objects.mapM fun (cell, t) => do
    let some obj := objectOf? schema.interp cell | throw (.unsupported "declaration")
    unless obj.definition.kind = t.assembly.family do throw (.unsupported "root family")
    return (obj, t.assembly)
  let objs := items.map Prod.fst
  unless decide (objs.map fun obj => nameKey obj.row.name).Nodup &&
      objs.all (fun obj => decide (obj.Agrees ∧ obj.Coherent objs)) &&
      (indexesOf objs).all (fun idx => (indexTable? objs idx.1).isSome) do throw .catalog
  return items

def projectTable (indexes : List IndexOrder.Pair) (pair : TableOrder.Pair) :
    Except Stop TableData := do
  let (table, a) := pair
  let some cells := tableCells? a | throw (.unsupported "records")
  unless cells.all (fun cell => decide (table.RecordSupported cell ∧
      table.AffinitySupported cell)) do throw (.unsupported "record shape or affinity")
  let rows := cells.map table.row
  let selected := IndexOrder.select table.name indexes
  let data ← selected.mapM fun (idx, tree) => do
    let some data := indexData? tree idx | throw (.unsupported "index shape, keys or order")
    unless rows.all (fun r => (expectedEntry idx.columns r).isSome) do
      throw (.unsupported "table key")
    return data
  return ⟨table, a.treeClaim, rows, data⟩

def materializeObjects {image : File.Image} {limits : Limits} (schema : Schema)
    (objects : List (Cell × ReadTree image limits))
    (allocation : Option TableOrder.Allocation := none) : Except Stop (List TableData) := do
  let items ← catalogItems schema objects
  let tables ← TableOrder.orderFor allocation items
  let indexes := IndexOrder.pairs items.reverse
  tables.mapM (projectTable indexes)

def materialize {file : Bytes} {limits : Limits} (schema : Schema)
    (snapshot : Snapshot file limits) (allocation : Option TableOrder.Allocation := none) :
    Except Stop (List TableData) :=
  materializeObjects schema snapshot.forest.objects allocation

/-- Independent acceptance criteria over the materialized rows. -/
def Quick (schema : Schema) (tables : List TableData) : Prop :=
  ∀ t ∈ tables,
    (∀ r ∈ t.rows, t.spec.NotNull r ∧ schema.constraints t.spec r = some true) ∧
    ∀ i ∈ t.indexes, i.entries.length = t.rows.length

instance (schema : Schema) (tables : List TableData) : Decidable (Quick schema tables) := by
  unfold Quick TableDef.NotNull; infer_instance

/-- Multiset equality includes multiplicities and the rowid suffix. Index
order is a precondition of our search. A NULL-bearing UNIQUE key is exempt. -/
def Corresponds (t : TableData) (i : IndexData) : Prop :=
  (∀ r ∈ t.rows, expectedEntry i.spec.columns r ≠ none) ∧
  i.entries.Pairwise (· < ·) ∧
  i.entries.Perm (t.rows.filterMap (expectedEntry i.spec.columns)) ∧
  (i.spec.unique = true → (t.rows.filterMap (uniqueKey i.spec.columns)).Nodup)

instance (t : TableData) (i : IndexData) : Decidable (Corresponds t i) := by
  unfold Corresponds; infer_instance

def Full (schema : Schema) (tables : List TableData) : Prop :=
  Quick schema tables ∧ ∀ t ∈ tables, ∀ i ∈ t.indexes, Corresponds t i

instance (schema : Schema) (tables : List TableData) : Decidable (Full schema tables) := by
  unfold Full; infer_instance

def Logical : Profile → Schema → List TableData → Prop
  | .quick => Quick
  | .full => Full

/-- Reuse the ordered report producer without reconstructing leaf-only
claims or losing freelist and overflow evidence. -/
def issues (schema : Schema) (tables : List TableData) : Except Stop (List Issue) := do
  let groups ← (tables.mapM (Report.rowIssues schema)).mapError (fun e => .unsupported (reprStr e))
  return tables.flatMap Report.countIssues ++ groups.flatten

structure Checked (schema : Schema) (file : Bytes) (limits : Limits)
    (allocation : Option TableOrder.Allocation := none) where
  snapshot : Snapshot file limits
  tables : List TableData
  projected : materialize schema snapshot allocation = .ok tables
  trace : List Issue
  produced : issues schema tables = .ok trace
  quick : Report.project .quick trace = [] ↔ Quick schema tables
  full : trace = [] ↔ Full schema tables

/-- Reuse a physical snapshot without rereading its trees. Audit both
verdicts against the independent table/index predicates before capping. -/
def inspect {file : Bytes} {limits : Limits} (schema : Schema) (s : Snapshot file limits)
    (allocation : Option TableOrder.Allocation := none) :
    Except Stop (Checked schema file limits allocation) :=
  match hm : materialize schema s allocation with
  | .error why => .error why
  | .ok ts => match hi : issues schema ts with
    | .error why => .error why
    | .ok xs =>
      if h : (Report.project .quick xs = [] ↔ Quick schema ts) ∧ (xs = [] ↔ Full schema ts)
      then .ok ⟨s, ts, hm, xs, hi, h.1, h.2⟩ else .error .disagreement

def scan (schema : Schema) (file : Bytes) (limits : Limits := {})
    (allocation : Option TableOrder.Allocation := none) :
    Except Stop (Checked schema file limits allocation) := do
  inspect schema (← read file limits) allocation

def run (schema : Schema) (file : Bytes) (profile : Profile)
    (budget : Budget := .limited Report.defaultLimit) (limits : Limits := {})
    (allocation : Option TableOrder.Allocation := none) : Except Stop Report.View :=
  (scan schema file limits allocation).map fun s => Report.observe profile budget s.trace

end Silmaril.Formats.Sqlite.Integrity.WholeImage
