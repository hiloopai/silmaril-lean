module

public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Intrinsic.Model.Thms
import Silmaril.Proofs.SSA.Isotope.LetIter.IntrinsicDefaultReflection

/-! # Categorical reflection into the default LetIter theory -/

public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic

open Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]
  [SemilatticeSup ε] [OrderBot ε] [EffectIteration ε]

/-- At a fixed small signature, categorical validity reflects into exact
native equivalence at every endpoint effect bound precisely when exact
equivalence already sequences every empty scrutinee. The free context is
empty, the bound context is arbitrary, and endpoints may contain iteration.
The effect order needs no top: each sequencing witness is typed at the
scrutinee's own structural effect. -/
theorem defaultReflection_iff_abortSequence (pe : ε) :
    (∀ {n : Nat} {β : BoundCtx τ n} {A : τ} {e : ε}
      (a b : Term Φ (Ctx.nil : Ctx Empty τ) β A e)
      (da : Derivation Φ (Ctx.nil : Ctx Empty τ) β a.val A)
      (db : Derivation Φ (Ctx.nil : Ctx Empty τ) β b.val A),
      RepairedLocallySmallValidity pe da db → Equiv pe .nil β a.val b.val A) ↔
    (∀ {n : Nat} {β : BoundCtx τ n} {t : Tm Empty Φ n} {A : τ},
      HasType Φ (Ctx.nil : Ctx Empty τ) β t Silmaril.empty →
        Equiv pe .nil β (.abort t) (.let₁ t (.abort (.bv 0))) A) :=
  defaultReflection_iff_abortSequence_proof pe

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic
