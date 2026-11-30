module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Plan.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Plan.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.BindEffects.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Bind.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Unfold.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Uniformity.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Assembly

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv Related)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν]

private theorem discharge : Discharge ν := by
  intro Γ n β a b A da db d openRule premises
  cases d with
  | iterFixpoint ha hb => exact iterUnfold_compares ha hb
  | iterNaturality ha hb hc => exact fun γ ρ => NativeFeedback.iterNaturality ha hb hc γ ρ
  | iterCodiagonal ha hb => exact fun γ ρ => NativeFeedback.iterCodiagonal ha hb γ ρ
  | iterUniformity ha hh hp hb hb' square =>
    exact iterUniformity_compares ha hh hp hb hb' square premises
  | iterBind ha hb => exact NativeFeedback.iterBind ha hb
  | bindOp ha hb => exact BindEffects.compares_bindOp ha hb
  | bindPair ha hb => exact BindEffects.compares_bindPair ha hb
  | bindCase ha hb hc => exact BindEffects.compares_bindCase ha hb hc
  | _ => exact False.elim openRule

variable {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {a b : LetIter.LocallyNameless.Tm ν Instr n} {A : SCType}
  {da : HasType Instr Γ β a A} {db : HasType Instr Γ β b A}

theorem compares (d : Deriv (⊥ : Bool) Γ da db) :
    Compares d :=
  compares_of discharge d

theorem compares_imported
    (da : LetIter.LocallyNameless.Derivation Instr Γ β a A)
    (db : LetIter.LocallyNameless.Derivation Instr Γ β b A)
    (h : Related (⊥ : Bool) Γ (LetParIter.nativeTyping da) (LetParIter.nativeTyping db))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (LetParIter.derivation da) γ ρ).MutuallySimulates
      (lower (LetParIter.derivation db) γ ρ) :=
  compares_imported_of discharge da db h γ ρ

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Assembly
