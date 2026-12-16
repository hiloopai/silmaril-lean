module

public import Silmaril.SSA.MorphismCompleteness.CellInstances
import Silmaril.Proofs.SSA.MorphismCompleteness.CellSteps

/-!
# The standard heap is not typical with variable points-to

New proofs for Neel Krishnaswami's C1, using the original
`Language.Typical` and the reserved-cell interpretation.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules.Proofs

open _root_.SSA Nom Ref Std HeapTypicality
open AssertionCompleteness (realize)
open Entailments (probe jump Tag)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

-- The pure evaluation induction follows HeapTypicality's transfer proof.
private theorem variable_eq (I : Implementation N) (v : Var Γ A) :
    I.model.var v = (model N).var v := by
  induction v <;> funext γ <;> simp only [Model.var, *]

private theorem value_eq (I : Implementation N) {e : Eff} (v : Tm sig e Γ A) :
    ∀ h : e = .pure, I.model.val (h ▸ v) = (model N).val (h ▸ v) := by
  induction v <;> intro h <;> cases h <;> funext γ <;> simp only [Model.val, variable_eq, *]
  case case.refl v _ _ _ _ _ => cases (model N).val v γ <;> rfl

/-- I1 for every choice of standard pure value equations. -/
theorem values (H : LocalHeap N) (v : Tm sig .pure Γ A) :
    H.impl.model.val v = (model N).val v := by
  exact value_eq H.impl v rfl

/-- Any class containing both witnesses fails typicality for the
common precondition language, even if it also varies the data. -/
theorem not_typical_in {K : Type*} (V : K → Allocation.World) (i j : K)
    (hi : V i = (ordinary ℕ).world) (hj : V j = (alternative ℕ).world) :
    ¬ (language V).Typical i := by
  intro typ
  apply Reserved.not_typical
  intro Δ k L r s P hs b
  cases b with
  | false => exact hs
  | true =>
    let valid := fun X : Allocation.World => (language (fun _ : Unit => X)).Valid () () r s P
    have a : valid (V i) := by rw [hi]; exact hs
    have c : valid (V j) := typ () r s P a j
    rw [hj] at c
    exact c

/-- A more economical test needs only two pure jumps and a Boolean
input. Both terms admit independent total typings by `Entailments.typed`. -/
theorem tag_separation :
    let test := fun H : LocalHeap ℕ =>
      EqReg (.arr (Tag sig) .top .one) (realize H.impl.model (jump sig [] true))
        (realize H.impl.model (jump sig [] false)) (probe .top (covered H.world))
    test (ordinary ℕ) ∧ ¬ test (alternative ℕ) := by
  constructor
  · apply (Entailments.probe_iff _ _).mpr
    exact fun γ w _ => Reserved.covers γ w
  · intro h
    have all := (Entailments.probe_iff _ _).mp h
    exact Reserved.uncovered (Γ := []) () 0 (all () (Set.mem_univ _))

/-- Removing the endpoint requirements changes I4. On a physical zero
the action succeeds, while observation of a logical cell faults. -/
theorem raw_read (l : Tm sig .pure Γ (.base .loc)) (γ : (Reserved.implementation N).model.env Γ) :
    let I := Reserved.implementation N
    let a := I.model.val l γ
    let w := Heap.single a (.num 0)
    I.machine.step ⟨SEOp.read, a⟩ w = some {Res.mk ∅ (Val.num 0, w)} ∧
      I.model.M.Faults (I.model.observe (.base .val) ((point I (reserved N) l.wk (.var .z)).fam γ)) w := by
  dsimp only
  constructor
  · change ((Heap.single _ (.num 0)).val _).map _ = _
    rw [single_val_self]
    rfl
  · by_contra h
    obtain ⟨v, hv, _⟩ := ReservedHeap.Proofs.observable l γ h
    rw [single_val_self] at hv
    cases v <;> simp [Reserved.encode] at hv

end Silmaril.SSA.MorphismCompleteness.CellRules.Proofs
