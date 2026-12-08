module

import Silmaril.Semantics.SQLite.Relational.Index.Defs

/-! # Proofs for the relational index specification

Proof bodies for theorems stated in
`Silmaril.Semantics.SQLite.Relational.Index.Thms`. -/

namespace Silmaril.SQLite.Relational.Index.Proofs

open Silmaril.SQLite.Relational.Index

/-- Full-index entry count bound. -/
theorem full_index_entries_le
    {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (rows : List (Option Int64 × (Fin spec.tableWidth → SqlValue)))
    (_full : spec.predicate = none) :
    (expectedEntries spec eval rows).length ≤ rows.length := by
  unfold expectedEntries
  exact List.length_filterMap_le _ rows

/-- Partial predicate trichotomy: included, excluded, or failed. -/
theorem partial_trichotomy
    {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (row : Fin spec.tableWidth → SqlValue) :
    rowIncluded spec eval row = some true ∨
    rowIncluded spec eval row = some false ∨
    rowIncluded spec eval row = none := by
  unfold rowIncluded
  generalize evalPredicate spec eval row = ep
  cases ep with
  | none => exact Or.inr (Or.inr rfl)
  | some truth =>
    cases truth with
    | sqlTrue => exact Or.inl rfl
    | sqlFalse => exact Or.inr (Or.inl rfl)
    | sqlNull => exact Or.inr (Or.inl rfl)

end Silmaril.SQLite.Relational.Index.Proofs
