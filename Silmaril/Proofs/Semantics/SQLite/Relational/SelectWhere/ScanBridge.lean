module

public import Silmaril.Semantics.SQLite.Relational.SelectWhere.ScanBridge.Defs

public section

namespace Silmaril.Proofs.Semantics.SQLite.Relational.SelectWhere.ScanBridge

open Silmaril.SQLite.Relational (SqlValue)
open Silmaril.SQLite.Relational.SelectWhere
open Silmaril.SQLite.Relational.SelectWhere.ScanBridge

@[simp] theorem fromCell_toCell (value : SqlValue) :
    fromCell (toCell value) = value := by
  cases value <;> rfl

@[simp] theorem lookupRow_rowOfList {width : Nat} (row : List SqlValue) (ref : Fin width) :
    lookupRow (rowOfList (width := width) row) ref = lookupSingle row ref := by
  simp [lookupRow, rowOfList, lookupSingle]

/-- Evaluating a single-table SELECT-WHERE footprint through the generic
schema-indexed table bridge gives the same answer and defined errors as the
original list-footprint evaluator. The answer is still the SELECT-WHERE bag
observation, so duplicate rows are preserved and output order is not claimed. -/
theorem evalTable1_tableOfLists {width : Nat} (meanings : FunctionMeanings)
    (query : Select1 width) (rows : List (List SqlValue)) :
    evalTable1 meanings query (tableOfLists rows) =
      evalSelect1 meanings query rows := by
  unfold evalTable1 evalSelect1 tableOfLists
  simp only [List.map_map]
  have hlookups :
      List.map (fun row => lookupRow (width := width) (rowOfList (width := width) row)) rows =
        List.map (fun row => lookupSingle (width := width) row) rows := by
    apply List.map_congr_left
    intro row _
    funext ref
    exact lookupRow_rowOfList row ref
  change (do
      let out ← evalEnvs meanings query.projection query.predicate
        (List.map (fun row => lookupRow (width := width) (rowOfList (width := width) row)) rows)
      pure (Answer.ofRows query.labels out)) =
    (do
      let out ← evalEnvs meanings query.projection query.predicate
        (List.map (fun row => lookupSingle (width := width) row) rows)
      pure (Answer.ofRows query.labels out))
  rw [hlookups]

@[simp] theorem lookupProductRow_productRowOfLists {sizes : List Nat}
    (row : List (List SqlValue)) (ref : QualifiedRef sizes) :
    lookupProductRow (productRowOfLists sizes row) ref =
      lookupQualified row sizes ref := by
  unfold lookupProductRow productRowOfLists rowOfList lookupQualified
  simp only [fromCell_toCell]
  cases h : row[ref.tableIndex.val]? with
  | none => simp
  | some table => simp

/-- Evaluating a general resolved SELECT-WHERE footprint through schema-indexed
product rows gives the same answer and defined errors as the original resolved
list footprint. -/
theorem evalProductRows_productRowsOfLists (meanings : FunctionMeanings)
    (query : SelectN) (rows : List (List (List SqlValue))) :
    evalProductRows meanings query (productRowsOfLists query.sizes rows) =
      evalSelectN meanings query rows := by
  unfold evalProductRows evalSelectN productRowsOfLists
  simp only [List.map_map]
  have hlookups :
      List.map (fun row => lookupProductRow (productRowOfLists query.sizes row)) rows =
        List.map (fun productRow => lookupQualified productRow query.sizes) rows := by
    apply List.map_congr_left
    intro row _
    funext ref
    exact lookupProductRow_productRowOfLists row ref
  change (do
      let out ← evalEnvs meanings query.projection query.predicate
        (List.map (fun row => lookupProductRow (productRowOfLists query.sizes row)) rows)
      pure (Answer.ofRows query.labels out)) =
    (do
      let out ← evalEnvs meanings query.projection query.predicate
        (List.map (fun productRow => lookupQualified productRow query.sizes) rows)
      pure (Answer.ofRows query.labels out))
  rw [hlookups]

@[simp] theorem DB_table_ofLists {sizes : List Nat}
    (tables : (index : Fin sizes.length) → List (List SqlValue))
    (index : Fin sizes.length) :
    DB.table (DB.ofLists (sizes := sizes) tables) index =
      tableOfLists (tables index) := rfl

end Silmaril.Proofs.Semantics.SQLite.Relational.SelectWhere.ScanBridge
