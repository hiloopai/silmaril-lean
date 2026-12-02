module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold

/-! # Loops certified by finite unfolding

`unfold_validAt_iff`: two LetIter programs (with loops), each related by a
native LetIter equation to the embedding of a finite LetCase term, are valid
in the repaired class exactly when those LetCase terms are repaired-equal.
The certificates are native derivations in LetIter's own theory, e.g.
finitely many `fixpoint` unfoldings whose residual loops sit in dead
branches; they are premises about syntax, not about equivalence of the two
programs. Validity of the loops then reduces to the LetCase comparator
(`EExpr.typed_iff`), with `PureInhabited` explicit.

Not covered: loops without such a certificate (unbounded or data-dependent
iteration counts).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

/-- **Validity of certified loops is repaired equivalence of their finite
unfoldings.** -/
theorem unfold_validAt_iff (hpi : PureInhabited (α := α) (Φ := Φ) pe) {n : Nat} {β : BoundCtx (Ty α) n}
    {A : Ty α} {a b : LetIter.LocallyNameless.Tm Empty Φ n}
    (da : LetIter.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a A)
    (db : LetIter.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β b A)
    {t u : Tm Empty Φ n} (dt : Derivation Φ Γ₀ β t A) (du : Derivation Φ Γ₀ β u A)
    (ua : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β a (Morphism.CaseIter.embed t) A)
    (ub : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β b (Morphism.CaseIter.embed u) A) :
    RepairedLocallySmallValidity pe da db ↔ AbortEquiv pe Γ₀ β t u A :=
  ANFProofs.unfold_validAt_iff hpi da db dt du ua ub

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
