module

public import Silmaril.Semantics.SQLite.Relational.Addition.Defs

public section

namespace Silmaril.SQLite.Relational.Addition.Proofs

open Silmaril.SQLite.Relational.Substitution

/-- The INTEGER branch of `Substitution.sqlArith` returns `a + b`.
By `Int64.toInt_add` and `Int.bmod_eq_of_le` this sum has its mathematical
value throughout the signed 64-bit range. -/
theorem sqlArith_add_exact_proof (a b : Int64)
    (lo : -9223372036854775808 ≤ a.toInt + b.toInt)
    (hi : a.toInt + b.toInt ≤ 9223372036854775807) :
    ∃ n : Int64, n.toInt = a.toInt + b.toInt ∧
      sqlArith .add (.integer a) (.integer b) = .ok (.integer n) := by
  refine ⟨a + b, ?_, rfl⟩
  rw [Int64.toInt_add]
  apply Int.bmod_eq_of_le
  · exact lo
  · exact Int.lt_of_le_of_lt hi (by decide)

/-- Choose each subtree's INTEGER before considering the row.
`Substitution.Expr.evalWith` evaluates both children in that row and calls
`Substitution.sqlArith` on their values. -/
theorem eval_exact_proof : Task.evalExact := by
  intro e z h
  induction h with
  | lit n _ _ => exact ⟨n, rfl, fun _ => rfl⟩
  | add _ _ lo hi ihLeft ihRight =>
    obtain ⟨a, rfl, ha⟩ := ihLeft
    obtain ⟨b, rfl, hb⟩ := ihRight
    obtain ⟨n, hn, ok⟩ := sqlArith_add_exact_proof a b (Int.le_trans (by decide) lo) hi
    refine ⟨n, hn, fun row => ?_⟩
    unfold ClosedExpr.eval at ha hb ⊢
    rw [Expr.evalWith, ha row, hb row]
    exact ok

/-- Apply `eval_exact_proof` to the empty input row used by `selectOne`. -/
theorem select_exact_proof : Task.selectExact := by
  intro e z h
  obtain ⟨n, hn, ok⟩ := eval_exact_proof e z h
  refine ⟨n, hn, ?_⟩
  unfold selectOne
  rw [ok (fun _ => none)]
  rfl

end Silmaril.SQLite.Relational.Addition.Proofs
