module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Plan.Defs
public import Silmaril.Semantics.Brookes.Divergence.Context.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Bind.Endpoints

/-! # Exact native SC iteration with an explicit seed binder -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback

open LetIter.ProofRelevant.LocallyNameless (HasType)
open LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv)
open LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {A B : SCType} {a : LetIter.LocallyNameless.Tm ν Instr n}
  {b : LetIter.LocallyNameless.Tm ν Instr (n + 1)}

/-- Exposing the seed binder preserves the exact lowered entries by
store-uniform ranked weak simulation in both directions. -/
theorem iterBind (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A)) :
    Native.Compares (Deriv.iterBind ha hb) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.iterBind ha hb

/-- Both exact endpoints have the same completed open words, productive
prefix families, and raw silent divergence under every parallel context. -/
theorem iterBind_parallelEquivalent (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A)) (γ : CtxDen Γ) (ρ : BoundDen β) :
    let p := lowerNative (.iter ha hb) γ ρ
    let q := lowerNative (.let₁ ha (.iter HasType.newest hb.underBinder)) γ ρ
    p.machine.ParallelEquivalent p.entry q.machine q.entry :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.iterBind_parallelEquivalent ha hb γ ρ

end Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback
