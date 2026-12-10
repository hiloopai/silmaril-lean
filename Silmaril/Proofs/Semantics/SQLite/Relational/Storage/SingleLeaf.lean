module

public import Silmaril.Semantics.SQLite.Relational.Storage.SingleLeaf.Defs
public import Silmaril.Formats.Sqlite.Integrity.Tree.Thms

public section

namespace Silmaril.Proofs.Semantics.SQLite.Relational.Storage.SingleLeaf

open Silmaril.Formats (Bytes)
open Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Tree
open Silmaril.SQLite.Relational

variable {Expr : Type}

namespace PagePremises

variable {file : Bytes} {header : Header} {root : Nat} {leaf : Leaf}

/-- Build the validated one-node rowid-tree statement from the explicit
single-leaf premises. -/
theorem tableTree (h : Silmaril.SQLite.Relational.Storage.SingleLeaf.PagePremises file header root leaf) :
    TableTree file header root (.leaf root leaf) := by
  refine {
    scope := h.scope
    root := rfl
    realized := BTree.At.leaf h.pageAt
    uniform := ?_
    nodup := ?_
    range := ?_
    pages := ?_
    ordered := h.ordered }
  · exact ⟨0, BTree.Uniform.leaf, by decide⟩
  · simp [BTree.pages, BTree.nodes]
  · intro number mem
    simp [BTree.pages, BTree.nodes] at mem
    subst number
    exact h.rootRange
  · intro entry mem
    simp [BTree.nodes] at mem
    rcases mem with rfl
    exact h.valid

/-- Extract explicit single-leaf premises from an already validated leaf tree,
plus the storage-support assumptions that `TableTree` deliberately does not
state. -/
theorem ofTableTree (physical : TableTree file header root (.leaf root leaf))
    (decoded : ∀ cell ∈ leaf.cells, cell.Decoded)
    (storageSupported : ∀ cell ∈ leaf.cells, ∀ value ∈ cell.record,
      Value.isNaN value = false) :
    Silmaril.SQLite.Relational.Storage.SingleLeaf.PagePremises file header root leaf := by
  have memNode : (root, TablePage.leaf leaf) ∈ (BTree.leaf root leaf).nodes := by
    simp [BTree.nodes]
  have memPage : root ∈ (BTree.leaf root leaf).pages := by
    simp [BTree.pages, BTree.nodes]
  have valid := physical.pages (root, TablePage.leaf leaf) memNode
  have pageAt : PageAt file header root (TablePage.leaf leaf) := by
    cases physical.realized with
    | leaf h => exact h
  exact {
    scope := physical.scope
    pageAt := pageAt
    rootRange := physical.range root memPage
    rootKind := pageAt.1
    layout := valid.1
    noFreeblock := valid.2.1
    localPayload := valid.2.2
    ordered := physical.ordered
    rowidsSortedUnique := by
      simpa [BTree.rows] using physical.rowids_lt
    decoded := decoded
    storageSupported := storageSupported }

/-- A successful validated walker returning a single leaf gives the physical
premises for the fragment, modulo the value-decoding support assumptions. -/
theorem ofWalkLeaf {tree : BTree}
    (walk : walk? file header root = some tree)
    (leafEq : tree = .leaf root leaf)
    (decoded : ∀ cell ∈ leaf.cells, cell.Decoded)
    (storageSupported : ∀ cell ∈ leaf.cells, ∀ value ∈ cell.record,
      Value.isNaN value = false) :
    Silmaril.SQLite.Relational.Storage.SingleLeaf.PagePremises file header root leaf := by
  subst tree
  exact ofTableTree (TableTree.of_walk? walk) decoded storageSupported

end PagePremises

namespace SingleLeafTable

variable {sem : TableSemantics SqlValue Affinity Expr}
variable {file : Bytes} {header : Header} {schema : TableSchema Affinity Expr}
variable {metadata : Silmaril.SQLite.Relational.Storage.SingleLeaf.TableMetadata schema} {leaf : Leaf}
variable {table : CheckedTable ValueModel.sqlValue sem schema}

/-- A single-leaf table is included in the general rowid-tree/table
interpretation by constructing the one-node tree and reusing the validated
`TableTree` boundary. -/
theorem toRowidTreeTable (h : Silmaril.SQLite.Relational.Storage.SingleLeaf.SingleLeafTable sem file header metadata leaf table) :
    Silmaril.SQLite.Relational.Storage.SingleLeaf.RowidTreeTable sem file header metadata table (.leaf metadata.rootPage leaf) := by
  exact {
    physical := PagePremises.tableTree h.page
    supported := by
      simpa [BTree.rows] using h.page.cellSupported
    rows := by
      simpa [BTree.rows] using h.rows }

/-- Consequently, the page rows are strictly ordered and have unique rowids,
using the existing `TableTree.rowids_lt` theorem rather than a new traversal. -/
theorem rowids_lt (h : Silmaril.SQLite.Relational.Storage.SingleLeaf.SingleLeafTable sem file header metadata leaf table) :
    ((leaf.cells.filterMap Cell.rowid).map Int64.toInt).Pairwise (· < ·) := by
  simpa [BTree.rows] using (toRowidTreeTable h).physical.rowids_lt

end SingleLeafTable

namespace RowidTreeTable

variable {sem : TableSemantics SqlValue Affinity Expr}
variable {file : Bytes} {header : Header} {schema : TableSchema Affinity Expr}
variable {metadata : Silmaril.SQLite.Relational.Storage.SingleLeaf.TableMetadata schema}
variable {table : CheckedTable ValueModel.sqlValue sem schema}

variable {tree : BTree}

/-- Every interpreted rowid tree has strictly ordered, hence unique, rowids. -/
theorem rowids_lt (h : Silmaril.SQLite.Relational.Storage.SingleLeaf.RowidTreeTable sem file header metadata table tree) :
    ((tree.rows.filterMap Cell.rowid).map Int64.toInt).Pairwise (· < ·) :=
  h.physical.rowids_lt

end RowidTreeTable

namespace DatabaseTablesRel

variable {Physical : Type} {sem : TableSemantics SqlValue Affinity Expr}
variable {base narrow : Silmaril.SQLite.Relational.Storage.SingleLeaf.TableRel Physical sem}
variable {physical : Physical} {db : PackedDatabase ValueModel.sqlValue sem}
variable {target : String}

/-- A single named table component can be specialized independently: callers
supply only the proof for that table under the narrower relation; all other
names reuse the base database relation. -/
theorem specialize [DecidableEq String]
    (hbase : Silmaril.SQLite.Relational.Storage.SingleLeaf.DatabaseTablesRel base physical db)
    (htarget : ∀ schema table, db target = some ⟨schema, table⟩ →
      narrow target physical schema table) :
    Silmaril.SQLite.Relational.Storage.SingleLeaf.DatabaseTablesRel (Silmaril.SQLite.Relational.Storage.SingleLeaf.specializeTable base target narrow) physical db := by
  intro name schema table present
  by_cases same : name = target
  · subst name
    simp [Silmaril.SQLite.Relational.Storage.SingleLeaf.specializeTable, htarget schema table present]
  · simp [Silmaril.SQLite.Relational.Storage.SingleLeaf.specializeTable, same, hbase name schema table present]

end DatabaseTablesRel

end Silmaril.Proofs.Semantics.SQLite.Relational.Storage.SingleLeaf
