module

public import Silmaril.SSA.NativeEquations.Padding.Defs

/-! # The pure padding square for feedback requests -/

public section

namespace SSA.NativeEquations.Padding.Proofs

variable {B E : Type} (X Y : E → Ty B) {Γ : Ctx (sig X Y)} (f : E)

theorem square :
    Eqv (.case (step (Γ := Γ) X Y f) (.inl (.var .z)) (.inr (pad X Y f).up.wk₁))
      ((paddedStep X Y f).substTop (pad X Y f)) := by
  have h := Eqv.pair_beta_pure (S := sig X Y) (Γ := X f :: Γ)
    (.var .z) .unit (.var (.s .z))
  have project : Eqv (S := sig X Y) (Γ := X f :: Γ)
      (.letpair (.pair (.var .z) .unit) (.var (.s .z))) (.var .z) := by
    simpa only [sig, requests, Tm.up, Tm.subst₂, Tm.subst, Subst.cons] using h
  simp only [sig, requests, step, pad, paddedStep, Tm.substTop, Tm.subst, Tm.up, Tm.wk₁,
    Tm.ren, Ren.lift, Subst.cons, Subst.lift]
  refine .case_congr ?_ (.refl _) (.refl _)
  apply Eqv.eop_congr
  change Eqv (S := sig X Y) (Γ := X f :: Γ) (.var .z)
    (.letpair (pad X Y f).up (.var (.s .z)))
  simpa only [sig, requests, pad, Tm.up] using project.symm

end SSA.NativeEquations.Padding.Proofs
