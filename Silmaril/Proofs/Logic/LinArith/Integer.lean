module

public import Silmaril.Logic.LinArith.Integer.Defs
public import Silmaril.Logic.LinArith.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.LinArith.Integer

open Silmaril.Logic.LinArith (Ineq System checkCert_sound)
open Silmaril.Logic.LinArith.Integer

theorem eval_cast (row : Ineq) (x : Assignment) :
    (eval row x : ℚ) = row.eval x.toRat := by
  unfold eval Ineq.eval
  induction row.coeffs with
  | nil => simp
  | cons entry rest ih => simp [ih, Assignment.toRat]

theorem holds_iff_rat (row : Ineq) (x : Assignment) :
    Holds row x ↔ row.Sat x.toRat := by
  rw [Holds, Ineq.Sat, ← eval_cast]
  exact Int.cast_le.symm

theorem feasible_relaxation {rows : System} :
    Feasible rows → Silmaril.Logic.LinArith.Feasible ℚ rows := by
  rintro ⟨x, satisfies⟩
  exact ⟨x.toRat, fun row member => (holds_iff_rat row x).mp (satisfies row member)⟩

private theorem feasible_append_row {rows : System} {row : Ineq} {x : Assignment}
    (satisfies : Satisfies rows x) (holds : Holds row x) : Feasible (rows ++ [row]) := by
  refine ⟨x, fun r member => ?_⟩
  rcases List.mem_append.mp member with old | new
  · exact satisfies r old
  · obtain rfl := List.mem_singleton.mp new
    exact holds

theorem splitBranches_sound {rows : System} {j : ℕ} {k : ℤ}
    (refutes : ∀ side, ¬ Silmaril.Logic.LinArith.Feasible ℚ (splitBranch rows j k side)) :
    ¬ Feasible rows := by
  rintro ⟨x, satisfies⟩
  by_cases atMost : x j ≤ k
  · apply refutes false
    apply feasible_relaxation
    apply feasible_append_row satisfies
    simpa [Holds, eval] using atMost
  · apply refutes true
    apply feasible_relaxation
    apply feasible_append_row satisfies
    have above : k + 1 ≤ x j := by omega
    simpa [Holds, eval] using neg_le_neg above

theorem checkSplit_sound {rows : System} {cert : SplitCertificate}
    (accepted : checkSplit rows cert = true) : ¬ Feasible rows := by
  rcases Bool.and_eq_true_iff.mp accepted with ⟨atMost, above⟩
  apply splitBranches_sound (j := cert.index) (k := cert.bound)
  intro side
  cases side
  · exact checkCert_sound atMost
  · exact checkCert_sound above

end Silmaril.Proofs.Logic.LinArith.Integer
