module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
public import Silmaril.Semantics.Brookes.Divergence.Context.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Unfold.Comparison

/-! # Exact native LetIter unfolding under SC interference -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native

open LetIter.ProofRelevant.LocallyNameless (HasType)
open LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {a : LetIter.LocallyNameless.Tm ν Instr n} {b : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
  {A B : SCType}

/-- The literal native unfolding endpoints of `Deriv.iterFixpoint` mutually simulate
at every free and bound environment. -/
theorem iterUnfold_compares (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A)) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.iter ha hb) γ ρ).MutuallySimulates
      (lowerNative (.let₁ ha (.case hb HasType.newest
        (.iter HasType.newest hb.underBinder.underBinder))) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Unfold.iterUnfold_compares ha hb γ ρ

/-- The same exact endpoints agree on completed open words, raw productive
prefix families and silent divergence in every finite parallel context. -/
theorem iterUnfold_parallelEquivalent (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A)) (γ : CtxDen Γ) (ρ : BoundDen β) :
    let p := lowerNative (.iter ha hb) γ ρ
    let q := lowerNative (.let₁ ha (.case hb HasType.newest
      (.iter HasType.newest hb.underBinder.underBinder))) γ ρ
    p.machine.ParallelEquivalent p.entry q.machine q.entry :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Unfold.iterUnfold_parallelEquivalent
    ha hb γ ρ

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native
