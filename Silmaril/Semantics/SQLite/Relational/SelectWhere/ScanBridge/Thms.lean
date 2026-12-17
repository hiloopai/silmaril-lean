module

public import Silmaril.Semantics.SQLite.Relational.SelectWhere.ScanBridge.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.SelectWhere.ScanBridge

/-! Public theorems for the generic scan-table bridge of SELECT-WHERE footprints. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.SelectWhere.ScanBridge

open Silmaril.SQLite.Relational (SqlValue)
open Silmaril.SQLite.Relational.SelectWhere

@[simp] theorem fromCell_toCell (value : SqlValue) :
    fromCell (toCell value) = value :=
  Silmaril.Proofs.Semantics.SQLite.Relational.SelectWhere.ScanBridge.fromCell_toCell value

@[simp] theorem lookupRow_rowOfList {width : Nat} (row : List SqlValue) (ref : Fin width) :
    lookupRow (rowOfList (width := width) row) ref = lookupSingle row ref :=
  Silmaril.Proofs.Semantics.SQLite.Relational.SelectWhere.ScanBridge.lookupRow_rowOfList row ref

/-- Evaluating a single-table SELECT-WHERE footprint through the generic
schema-indexed table bridge gives the same answer and defined errors as the
original list-footprint evaluator. -/
theorem evalTable1_tableOfLists {width : Nat} (meanings : FunctionMeanings)
    (query : Select1 width) (rows : List (List SqlValue)) :
    evalTable1 meanings query (tableOfLists rows) = evalSelect1 meanings query rows :=
  Silmaril.Proofs.Semantics.SQLite.Relational.SelectWhere.ScanBridge.evalTable1_tableOfLists
    meanings query rows

@[simp] theorem lookupProductRow_productRowOfLists {sizes : List Nat}
    (row : List (List SqlValue)) (ref : QualifiedRef sizes) :
    lookupProductRow (productRowOfLists sizes row) ref = lookupQualified row sizes ref :=
  Silmaril.Proofs.Semantics.SQLite.Relational.SelectWhere.ScanBridge.lookupProductRow_productRowOfLists
    row ref

/-- Evaluating a general resolved SELECT-WHERE footprint through schema-indexed
product rows gives the same answer and defined errors as the original resolved
list footprint. -/
theorem evalProductRows_productRowsOfLists (meanings : FunctionMeanings)
    (query : SelectN) (rows : List (List (List SqlValue))) :
    evalProductRows meanings query (productRowsOfLists query.sizes rows) =
      evalSelectN meanings query rows :=
  Silmaril.Proofs.Semantics.SQLite.Relational.SelectWhere.ScanBridge.evalProductRows_productRowsOfLists
    meanings query rows

@[simp] theorem DB_table_ofLists {sizes : List Nat}
    (tables : (index : Fin sizes.length) → List (List SqlValue))
    (index : Fin sizes.length) :
    DB.table (DB.ofLists (sizes := sizes) tables) index = tableOfLists (tables index) :=
  Silmaril.Proofs.Semantics.SQLite.Relational.SelectWhere.ScanBridge.DB_table_ofLists tables index

end Silmaril.SQLite.Relational.SelectWhere.ScanBridge
