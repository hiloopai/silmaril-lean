module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Plan.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Comparison
public import Silmaril.Semantics.Brookes.Divergence.Context.Defs
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Renaming.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Thms
import all Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Comparison
import all Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Observations

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Unfold

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence
open Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw
  (loop unfoldLoop fixpointPhases fixpointPhases_entry Phases.comparison forward backward)

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {a : LetIter.LocallyNameless.Tm ν Instr n} {b : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
  {A B : SCType}

private theorem lower_unfolded_eq (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A)) (γ : CtxDen Γ) (ρ : BoundDen β) :
    lowerNative (.let₁ ha (.case hb HasType.newest
      (.iter HasType.newest hb.underBinder.underBinder))) γ ρ =
      unfoldLoop (lowerNative ha γ ρ) (fun current => lowerNative hb γ (ρ, current)) := by
  simp only [lowerNative, unfoldLoop]
  congr 1
  funext saved
  congr 1
  funext result
  cases result with
  | inl _ => rfl
  | inr first =>
    change loop (.returning first) (fun current =>
        lowerNative ((hb.underBinder (X := A)).underBinder (X := A)) γ
          (((ρ, saved), first), current)) =
      loop (.returning first) (fun current => lowerNative hb γ (ρ, current))
    apply congrArg (loop (.returning first))
    funext current
    exact (Native.lowerNative_underBinder (hb.underBinder (X := A)) γ (ρ, saved) first current).trans
      (Native.lowerNative_underBinder hb γ ρ saved current)

private theorem unfold_comparison (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A)) (γ : CtxDen Γ) (ρ : BoundDen β) :
    IterationLaw.Compares (lowerNative (.iter ha hb) γ ρ)
      (lowerNative (.let₁ ha (.case hb HasType.newest
        (.iter HasType.newest hb.underBinder.underBinder))) γ ρ) := by
  rw [lower_unfolded_eq ha hb γ ρ]
  let seed := lowerNative ha γ ρ
  let body current := lowerNative hb γ (ρ, current)
  exact ⟨(fixpointPhases seed body).comparison, fixpointPhases_entry seed body⟩

public theorem iterUnfold_compares (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A)) : Native.Compares (.iterFixpoint ha hb) := by
  intro γ ρ
  obtain ⟨c, h⟩ := unfold_comparison ha hb γ ρ
  exact ⟨⟨forward c, (0 : Nat), h⟩, ⟨backward c, (0 : Nat), h⟩⟩

public theorem iterUnfold_parallelEquivalent (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A)) (γ : CtxDen Γ) (ρ : BoundDen β) :
    let p := lowerNative (.iter ha hb) γ ρ
    let q := lowerNative (.let₁ ha (.case hb HasType.newest
      (.iter HasType.newest hb.underBinder.underBinder))) γ ρ
    p.machine.ParallelEquivalent p.entry q.machine q.entry :=
  (unfold_comparison ha hb γ ρ).parallelEquivalent

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Unfold
