module

public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Intrinsic.Model.Thms

/-! # Reflection into exact LetIter in a fixed signature -/

public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic

open Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic
  (RepairedLocallySmallValidity abortEquiv_iff_repairedLocallySmallValidity)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]
  [SemilatticeSup ε] [OrderBot ε] [EffectIteration ε]

theorem defaultReflection_iff_abortSequence_proof (pe : ε) :
    (∀ {n : Nat} {β : BoundCtx τ n} {A : τ} {e : ε}
      (a b : Term Φ (Ctx.nil : Ctx Empty τ) β A e)
      (da : Derivation Φ (Ctx.nil : Ctx Empty τ) β a.val A)
      (db : Derivation Φ (Ctx.nil : Ctx Empty τ) β b.val A),
      RepairedLocallySmallValidity pe da db → Equiv pe .nil β a.val b.val A) ↔
    (∀ {n : Nat} {β : BoundCtx τ n} {t : Tm Empty Φ n} {A : τ},
      HasType Φ (Ctx.nil : Ctx Empty τ) β t Silmaril.empty →
        Equiv pe .nil β (.abort t) (.let₁ t (.abort (.bv 0))) A) := by
  constructor
  · intro reflection n β t A ht
    obtain ⟨d⟩ := Derivation.ofHasType ht
    let da := Derivation.abort (C := A) d
    let db := Derivation.let₁ d (Derivation.abort (C := A) (.bv (ι := 0)))
    -- Both witnesses fit under the scrutinee's own effect; no top effect is needed.
    exact reflection (e := t.effect) ⟨_, da.toHasType, le_rfl⟩
      ⟨_, db.toHasType, sup_le le_rfl bot_le⟩ da db
      ((abortEquiv_iff_repairedLocallySmallValidity pe da db).mp (.sequence ht))
  · intro sequence n β A e a b da db valid
    exact ((abortEquiv_iff_repairedLocallySmallValidity pe da db).mpr valid).toEquiv_of_sequence
      sequence

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic
