module

public import Silmaril.Proofs.Calculi.SSABridge.Reflection.Congruence

/-! # Recover a source pure state map and the strict source square -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Reflection

open Isotope LetIter.LocallyNameless

variable {S : SSA.Sig} {n : Nat} {β : BoundCtx (Ty S.Base) n}
  {a : Tm Empty (Op S) n} {h b b' : Tm Empty (Op S) (n + 1)}
  {A A' B : Ty S.Base}

theorem Lifts.uniformity
    (ha : HasType (Op S) .nil β a A)
    (hh : HasType (Op S) .nil (β.snoc A) h A') (hp : Pure false h)
    (hb : HasType (Op S) .nil (β.snoc A) b (coprod B A))
    (hb' : HasType (Op S) .nil (β.snoc A') b' (coprod B A'))
    (square : Lifts (β.snoc A) (.case b (.inl (.bv 0)) (.inr h.underBinder))
      (b'.underBinder.instantiate h) (coprod B A')) :
    Lifts β (.iter a b) (.iter (.let₁ a h) b') B := by
  intro Γ ρ e
  obtain ⟨x, hx⟩ := rep (ha.renameAlong e)
  obtain ⟨s, hs⟩ := rep (hh.renameAlong (extend e A))
  obtain ⟨v, rfl⟩ := pure_of_toIter s (hs.symm ▸ hp.rename (Tm.up ρ))
  obtain ⟨l, hl⟩ := rep (hb.renameAlong (extend e A))
  obtain ⟨r, hr⟩ := rep (hb'.renameAlong (extend e A'))
  have sq := square (extend e A)
  refine lift_of (SSA.Eqv.unif x v l r (sq.eqv ?_ ?_)) ?_ ?_
  · simp only [toIter, index, toIter_wk₁, hs, Tm.rename, Tm.rename_underBinder]
    erw [hl]
    rfl
  · rw [toIter_up] at hs
    erw [toIter_substTop, hr, hs, Tm.rename_instantiate, Tm.rename_underBinder]
  · exact congrArg₂ Tm.iter hx hl
  · exact congrArg₂ Tm.iter (congrArg₂ Tm.let₁ hx hs) hr

end Silmaril.Calculi.SSABridge.Proofs.Reflection
