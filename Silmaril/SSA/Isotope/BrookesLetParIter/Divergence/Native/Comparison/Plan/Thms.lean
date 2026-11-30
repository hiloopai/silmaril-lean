module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Plan.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Plan

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native

open LetIter.ProofRelevant.LocallyNameless (HasType)
open LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv Related)
open LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a b : LetIter.LocallyNameless.Tm ν Instr n} {A : SCType}
  {da : HasType Instr Γ β a A} {db : HasType Instr Γ β b A}

/-- Discharging the local obligations gives comparison for every typed witness. -/
theorem compares_of (rules : Discharge ν) (d : Deriv (⊥ : Bool) Γ da db) : Compares d :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.compares_of rules d

/-- Apply the constructor obligations to an actual imported native witness
and transport both endpoints to the canonical parallel lowering. -/
theorem compares_imported_of (rules : Discharge ν)
    (left : LetIter.LocallyNameless.Derivation Instr Γ β a A)
    (right : LetIter.LocallyNameless.Derivation Instr Γ β b A)
    (h : Related (⊥ : Bool) Γ (LetParIter.nativeTyping left) (LetParIter.nativeTyping right))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (LetParIter.derivation left) γ ρ).MutuallySimulates
      (lower (LetParIter.derivation right) γ ρ) := by
  rw [← lowerNative_nativeTyping left, ← lowerNative_nativeTyping right]
  exact h.elim fun d => compares_of rules d γ ρ

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native
