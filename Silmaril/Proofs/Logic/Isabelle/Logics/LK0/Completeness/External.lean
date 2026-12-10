module

public import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Derivations.Structural
public import Silmaril.Logic.Isabelle.Logics.LK0.Completeness.Defs

/-! A scope-zero external premise need not be usable at positive scope in ND. -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness

open Silmaril.Logic.Isabelle.Logics.LK0
open Silmaril.Logic.Institution.Examples
open Derivations

variable {k : ℕ}

open Native (atZero atOne judgment)

private theorem scopes (r : Silmaril.Consequence.FirstOrder.ND.Rule signature k) :
    ∀ j ∈ r.prems, r.concl.k ≤ j.k := by
  cases r <;> simp [Silmaril.Consequence.FirstOrder.ND.Rule.prems,
    Silmaril.Consequence.FirstOrder.ND.Rule.concl]

private theorem sound_positive :
    (Silmaril.Consequence.FirstOrder.ND.system signature).LocallySound
      (fun (M : Model) j => 0 < j.k → j.ValidIn M) := by
  rintro M r _ _ ⟨hs, rfl, rfl⟩ hp hk
  apply Silmaril.Consequence.FirstOrder.ND.locallySound M r _ _ ⟨hs, rfl, rfl⟩
  exact fun j hj => hp j hj (lt_of_lt_of_le hk (scopes r.2 j hj))

theorem scope_obstruction : ¬ (Silmaril.Consequence.FirstOrder.ND.system signature).derives [atZero] atOne := by
  let M : Model := ⟨Unit, ⟨()⟩, fun _ _ => (), fun _ _ => False⟩
  intro d
  have hv := Silmaril.Consequence.DerivationSystem.derives_soundFor sound_positive _ _ d M
    (List.forall_mem_singleton.mpr (fun h => (Nat.lt_irrefl 0 h).elim)) (Nat.zero_lt_succ _)
  exact hv (fun _ => ()) (fun _ h => nomatch h)

theorem shift_external : FirstOrder.system.derives [judgment atZero] (judgment atOne) := by
  have h : FirstOrder.system.derives [judgment atZero] (judgment atZero) :=
    ⟨_, .assume (.head _), rfl⟩
  have d := infer (.shift [] (judgment atZero).goal) (List.forall_mem_singleton.mpr h)
  simpa [judgment, atOne, atZero, FirstOrder.Fact.shift, FirstOrder.shiftSeq, FirstOrder.shiftSide,
    UFOL.Formula.shift, Expr.shift, Native.formula_rename] using d

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness
