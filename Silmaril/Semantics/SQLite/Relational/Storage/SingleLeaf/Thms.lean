module

public import Silmaril.Semantics.SQLite.Relational.Storage.SingleLeaf.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.Storage.SingleLeaf

/-!
# Theorems for the ordinary single-leaf rowid-table bridge

The central inclusion constructs the general rowid-tree/table interpretation
from explicit single-leaf page premises.  A local soundness lemma connects a
successful validated `Integrity.Tree.walk?` leaf result to those premises,
subject to the current value-decoding support assumptions (decoded record fields
and no REAL NaNs).  No native SQLite runtime or binary decoder equivalence is
claimed here.
-/

public section

namespace Silmaril.SQLite.Relational.Storage.SingleLeaf

open Silmaril.Formats (Bytes)
open Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Tree
open Silmaril.SQLite.Relational

variable {Expr : Type}

namespace PagePremises

variable {file : Bytes} {header : Header} {root : Nat} {leaf : Leaf}

theorem tableTree (h : PagePremises file header root leaf) :
    TableTree file header root (.leaf root leaf) :=
  Silmaril.Proofs.Semantics.SQLite.Relational.Storage.SingleLeaf.PagePremises.tableTree h

theorem ofTableTree (physical : TableTree file header root (.leaf root leaf))
    (decoded : ∀ cell ∈ leaf.cells, cell.Decoded)
    (storageSupported : ∀ cell ∈ leaf.cells, ∀ value ∈ cell.record,
      Value.isNaN value = false) :
    PagePremises file header root leaf :=
  Silmaril.Proofs.Semantics.SQLite.Relational.Storage.SingleLeaf.PagePremises.ofTableTree
    physical decoded storageSupported

theorem ofWalkLeaf {tree : BTree}
    (walk : walk? file header root = some tree)
    (leafEq : tree = .leaf root leaf)
    (decoded : ∀ cell ∈ leaf.cells, cell.Decoded)
    (storageSupported : ∀ cell ∈ leaf.cells, ∀ value ∈ cell.record,
      Value.isNaN value = false) :
    PagePremises file header root leaf :=
  Silmaril.Proofs.Semantics.SQLite.Relational.Storage.SingleLeaf.PagePremises.ofWalkLeaf
    walk leafEq decoded storageSupported

end PagePremises

namespace SingleLeafTable

variable {sem : TableSemantics SqlValue Affinity Expr}
variable {file : Bytes} {header : Header} {schema : TableSchema Affinity Expr}
variable {metadata : TableMetadata schema} {leaf : Leaf}
variable {table : CheckedTable ValueModel.sqlValue sem schema}

theorem toRowidTreeTable (h : SingleLeafTable sem file header metadata leaf table) :
    RowidTreeTable sem file header metadata table (.leaf metadata.rootPage leaf) :=
  Silmaril.Proofs.Semantics.SQLite.Relational.Storage.SingleLeaf.SingleLeafTable.toRowidTreeTable h

theorem rowids_lt (h : SingleLeafTable sem file header metadata leaf table) :
    ((leaf.cells.filterMap Cell.rowid).map Int64.toInt).Pairwise (· < ·) :=
  Silmaril.Proofs.Semantics.SQLite.Relational.Storage.SingleLeaf.SingleLeafTable.rowids_lt h

end SingleLeafTable

namespace RowidTreeTable

variable {sem : TableSemantics SqlValue Affinity Expr}
variable {file : Bytes} {header : Header} {schema : TableSchema Affinity Expr}
variable {metadata : TableMetadata schema}
variable {table : CheckedTable ValueModel.sqlValue sem schema}
variable {tree : BTree}

theorem rowids_lt (h : RowidTreeTable sem file header metadata table tree) :
    ((tree.rows.filterMap Cell.rowid).map Int64.toInt).Pairwise (· < ·) :=
  Silmaril.Proofs.Semantics.SQLite.Relational.Storage.SingleLeaf.RowidTreeTable.rowids_lt h

end RowidTreeTable

namespace DatabaseTablesRel

variable {Physical : Type} {sem : TableSemantics SqlValue Affinity Expr}
variable {base narrow : TableRel Physical sem}
variable {physical : Physical} {db : PackedDatabase ValueModel.sqlValue sem}
variable {target : String}

theorem specialize [DecidableEq String]
    (hbase : DatabaseTablesRel base physical db)
    (htarget : ∀ schema table, db target = some ⟨schema, table⟩ →
      narrow target physical schema table) :
    DatabaseTablesRel (specializeTable base target narrow) physical db :=
  Silmaril.Proofs.Semantics.SQLite.Relational.Storage.SingleLeaf.DatabaseTablesRel.specialize
    hbase htarget

end DatabaseTablesRel

end Silmaril.SQLite.Relational.Storage.SingleLeaf
