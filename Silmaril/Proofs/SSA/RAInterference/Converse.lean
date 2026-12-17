module

public import Silmaril.SSA.RAInterference.Boundary.Defs
import Silmaril.Proofs.SSA.RAInterference.Placement

/-! Closed trace inclusion can forget a change to the final reader. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

open RAInterference.Boundary RARelease.Boundary

private theorem drop_get {i : Fin n} (l : Placed w x (.get i (fun _ => p)) a xs) :
    Placed w x p a xs := by
  generalize eq : Prog.get i (fun _ => p) = q at l
  induction l with
  | done => cases eq
  | skip _ ih => exact .skip (ih eq)
  | get _ _ _ t _ => cases eq; exact relax t le_sup_left le_rfl
  | put => cases eq

theorem converse : RARelease.Traces.Incl discard.concrete skip.concrete ∧
    ¬ Matches discard skip := by
  refine ⟨concrete_incl_iff.mpr (fun _ _ _ h => drop_get h), fun h => ?_⟩
  have ha := heap_valid.causal (base 0) (by simp [heap])
  have read : Eval heap (.load 0) (base 0).view ((base 0).view ⊔ high.view) true :=
    .ask high (by simp [heap]) rfl (by simp [base, high, Msg.time]) .ret
  have r := h _ _ _ _ _ heap_valid ha (.get read .ret)
  have finish {w} (run : Run skip heap (base 0).view heap w false) : w = (base 0).view := by
    cases run; rfl
  have eq := congrFun (finish r) 0
  simp [base, high] at eq

end SSA.RAInterference.Proofs
