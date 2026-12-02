module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Thms

/-! # Proofs for loops certified by finite unfolding -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ANFProofs

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity abortEquiv_iff_repairedLocallySmallValidity)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

/-- Loops with native LetIter certificates to finite LetCase terms are valid
exactly when the finite terms are repaired-equal. -/
theorem unfold_validAt_iff (hpi : PureInhabited (α := α) (Φ := Φ) pe) {n : Nat} {β : BoundCtx (Ty α) n}
    {A : Ty α} {a b : LetIter.LocallyNameless.Tm Empty Φ n}
    (da : LetIter.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a A)
    (db : LetIter.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β b A)
    {t u : Tm Empty Φ n} (dt : Derivation Φ Γ₀ β t A) (du : Derivation Φ Γ₀ β u A)
    (ua : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β a (Morphism.CaseIter.embed t) A)
    (ub : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β b (Morphism.CaseIter.embed u) A) :
    RepairedLocallySmallValidity pe da db ↔ AbortEquiv pe Γ₀ β t u A := by
  have va : RepairedLocallySmallValidity pe da (Morphism.CaseIter.derivation dt) :=
    (abortEquiv_iff_repairedLocallySmallValidity pe da _).mp (.equiv ua)
  have vb : RepairedLocallySmallValidity pe db (Morphism.CaseIter.derivation du) :=
    (abortEquiv_iff_repairedLocallySmallValidity pe db _).mp (.equiv ub)
  constructor
  · intro h
    refine (EExpr.typed_iff hpi dt du).mpr ?_
    intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coh shared pure
    exact (va J M coh shared pure).symm.trans ((h J M coh shared pure).trans (vb J M coh shared pure))
  · intro h
    have v : Stop.Pure.ValidAt pe dt du := Stop.Pure.validAt_of_abortEquiv dt du h
    intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coh shared pure
    exact (va J M coh shared pure).trans ((v J M coh shared pure).trans (vb J M coh shared pure).symm)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ANFProofs
