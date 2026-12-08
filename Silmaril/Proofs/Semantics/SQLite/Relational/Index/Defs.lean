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

/-- Partial predicate trichotomy: included or not. -/
theorem partial_trichotomy
    {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (row : Fin spec.tableWidth → SqlValue) :
    rowIncluded spec eval row = true ∨ rowIncluded spec eval row = false := by
  cases rowIncluded spec eval row
  · exact Or.inr rfl
  · exact Or.inl rfl

end Silmaril.SQLite.Relational.Index.Proofs
