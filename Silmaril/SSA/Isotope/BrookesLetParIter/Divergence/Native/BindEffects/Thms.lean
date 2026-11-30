module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Plan.Defs
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.BindEffects.Endpoints

/-! # Exact native SC comparisons for operator, pair, and case binding -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native.BindEffects

open LetIter.ProofRelevant.LocallyNameless (HasType)
open LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv)
open LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {A B C : SCType}

/-- Extract the operand before the operator call. The call and continuation
have the same order and the same store transitions at both typed endpoints. -/
theorem compares_bindOp {f : Instr} {a : LetIter.LocallyNameless.Tm ν Instr n}
    {c : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (ha : HasType Instr Γ β a (instrSrc f))
    (hc : HasType Instr Γ (.snoc β (instrTrg f)) c C) :
    Compares (Deriv.bindOp (f := f) ha hc) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.BindEffects.compares_bindOp ha hc

/-- Both endpoints evaluate the product once and pass its components to the body. -/
theorem compares_bindPair {a : LetIter.LocallyNameless.Tm ν Instr n}
    {c : LetIter.LocallyNameless.Tm ν Instr (n + 2)}
    (ha : HasType Instr Γ β a (product A B))
    (hc : HasType Instr Γ (.snoc (.snoc β A) B) c C) :
    Compares (Deriv.bindPair ha hc) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.BindEffects.compares_bindPair ha hc

/-- Both endpoints evaluate the scrutinee once and run the same selected branch. -/
theorem compares_bindCase {e : LetIter.LocallyNameless.Tm ν Instr n}
    {l r : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (he : HasType Instr Γ β e (coprod A B))
    (hl : HasType Instr Γ (.snoc β A) l C)
    (hr : HasType Instr Γ (.snoc β B) r C) :
    Compares (Deriv.bindCase he hl hr) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.BindEffects.compares_bindCase he hl hr

/-- Recover both inclusions of completed open words, raw productive prefix
families, and raw silent divergence for the exact lowered entries. -/
theorem observations_of_compares {a b : LetIter.LocallyNameless.Tm ν Instr n}
    {ha : HasType Instr Γ β a A} {hb : HasType Instr Γ β b A}
    {d : Deriv (⊥ : Bool) Γ ha hb} (h : Compares d) (γ : CtxDen Γ) (ρ : BoundDen β) :
    let p := lowerNative ha γ ρ
    let q := lowerNative hb γ ρ
    p.machine.ObservationsLE p.entry q.machine q.entry ∧
      q.machine.ObservationsLE q.entry p.machine p.entry :=
  mutual_observations (h γ ρ)

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native.BindEffects
