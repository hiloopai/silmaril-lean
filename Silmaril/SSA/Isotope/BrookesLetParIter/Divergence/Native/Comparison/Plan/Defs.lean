module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs

/-! # Constructor obligations for the imported native equation -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native

open LetIter.ProofRelevant.LocallyNameless (HasType)
open LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv)
open LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a b : LetIter.LocallyNameless.Tm ν Instr n} {A : SCType}
  {da : HasType Instr Γ β a A} {db : HasType Instr Γ β b A}

/-- Compare the typed endpoints for every pair of environments. -/
def Compares (_ : Deriv (⊥ : Bool) Γ da db) : Prop :=
  ∀ (γ : CtxDen Γ) (ρ : BoundDen β), (lowerNative da γ ρ).MutuallySimulates (lowerNative db γ ρ)

/-- Induction hypotheses made available in the local constructor obligation.
In particular, uniformity receives the comparison of its actual typed square. -/
def Premises : Deriv (⊥ : Bool) Γ da db → Prop
  | .iterUniformity _ _ _ _ _ square => Compares square
  | _ => True

/-- The local cases remaining after congruence closure and the proved native laws. -/
def OpenRule : Deriv (⊥ : Bool) Γ da db → Prop
  | .bindOp _ _ | .bindPair _ _ | .bindCase _ _ _ => True
  | .iterFixpoint _ _ | .iterNaturality _ _ _ | .iterCodiagonal _ _
  | .iterUniformity _ _ _ _ _ _ | .iterBind _ _ => True
  | _ => False

/-- Each open rule is discharged at its literal typed endpoints, with
induction hypotheses for its recursive children. -/
def Discharge (ν : Type) [DecidableEq ν] : Prop :=
  ∀ {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
    {a b : LetIter.LocallyNameless.Tm ν Instr n} {A : SCType}
    {da : HasType Instr Γ β a A} {db : HasType Instr Γ β b A}
    (d : Deriv (⊥ : Bool) Γ da db), OpenRule d → Premises d → Compares d

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native
