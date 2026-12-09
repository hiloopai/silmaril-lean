module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold.Thms
public import Silmaril.Raw.SSA.Isotope.Morphism.CaseIter.Monadic

/-! # Proofs: the converse of cyclic observational soundness -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal Separated choiceModel PureInhabited
  ChoiceRuns mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LetIter.Semantics.Categorical.Syntactic (abortEquiv_iff_repairedLocallySmallValidity)
open Silmaril.Isotope.Semantics (BoundEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {n : Nat} {β : BoundCtx (Ty α) n} {a b : ITm Empty Φ n} {A : Ty α}

theorem obsRuns_iff_irun_proof (da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A)
    (db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A) :
    ObsRuns pe β a b A ↔ ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β, Separated ρ →
      irun (choiceModel pe ch) da ρ = irun (choiceModel pe ch) db ρ := by
  refine forall_congr' fun ch => forall_congr' fun htot => forall_congr' fun ρ => forall_congr' fun _ => ?_
  rw [irun_obs htot da, irun_obs htot db]
  exact ⟨fun e => Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes_injective e, fun e => by rw [e]⟩

/-- **Certified loops reflect.** -/
theorem abortEquiv_iff_obsRuns_of_unfold_proof [DecidableEq α] (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    (da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A) (db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A)
    {t u : LetCase.LocallyNameless.Tm Empty Φ n}
    (dt : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β t A)
    (du : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β u A)
    (ua : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β a (Morphism.CaseIter.embed t) A)
    (ub : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β b (Morphism.CaseIter.embed u) A) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β a b A ↔ ObsRuns pe β a b A := by
  refine ⟨fun h ch htot ρ _ => obs_eq_of_abortEquiv htot da db h ρ, fun h => ?_⟩
  have hc : ChoiceRuns pe dt du := by
    intro ch htot ρ sep
    have e₁ : irun (choiceModel pe ch) da ρ = mrun (choiceModel pe ch) dt ρ :=
      (irun_choice_eq_of_abortEquiv htot da (Morphism.CaseIter.derivation dt) (.equiv ua) ρ).trans
        (Morphism.CaseIter.denote_derivation _ _ dt _ ρ)
    have e₂ : irun (choiceModel pe ch) db ρ = mrun (choiceModel pe ch) du ρ :=
      (irun_choice_eq_of_abortEquiv htot db (Morphism.CaseIter.derivation du) (.equiv ub) ρ).trans
        (Morphism.CaseIter.denote_derivation _ _ du _ ρ)
    exact e₁.symm.trans (((obsRuns_iff_irun_proof da db).mp h ch htot ρ sep).trans e₂)
  exact (abortEquiv_iff_repairedLocallySmallValidity pe da db).mpr
    ((LetCase.Structural.Finite.Stop.PureAtom.unfold_validAt_iff hpi da db dt du ua ub).mpr
      (LetCase.Structural.Finite.Stop.PureAtom.EExpr.abortEquiv_of_choiceRuns hpi dt du hc))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
