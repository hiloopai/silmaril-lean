module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Defs
public import Silmaril.SSA.Isotope.LetIter.Thms

/-! # Exact native SC endpoints of proof-relevant typed equations -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback

open LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv)
open LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

/-- Regard an SC lowering as a pointed shared-store machine. -/
def pointed {A : Type} (p : Lowered A) : Pointed Store A :=
  ⟨p.Control, p.entry, p.machine⟩

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {s t : LetIter.LocallyNameless.Tm ν Instr n} {A : SCType}
  {hs : HasType Instr Γ β s A} {ht : HasType Instr Γ β t A}

/-- Bilateral store-uniform weak simulation of the exact typed endpoints. -/
def Simulates (_d : Deriv (⊥ : Bool) Γ hs ht) (γ : CtxDen Γ) (ρ : BoundDen β) :
    Prop :=
  (pointed (lowerNative hs γ ρ)).MutuallySimulates (pointed (lowerNative ht γ ρ))

/-- Bilateral inclusion in the existing raw machine observation order. -/
def SameObservations (_d : Deriv (⊥ : Bool) Γ hs ht)
    (γ : CtxDen Γ) (ρ : BoundDen β) : Prop :=
  let p := lowerNative hs γ ρ
  let q := lowerNative ht γ ρ
  p.machine.ObservationsLE p.entry q.machine q.entry ∧
    q.machine.ObservationsLE q.entry p.machine p.entry

end Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback
