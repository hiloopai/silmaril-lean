module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs

/-! # Ranked comparison of exact canonical SC LetParIter lowerings -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

/-- Schedule the two machines at their canonical parallel entry. -/
def Lowered.parallel {A B : Type} (p : Lowered A) (q : Lowered B) : Lowered (A × B) :=
  ⟨_, (p.entry, q.entry), p.machine.parallel q.machine⟩

/-- Start the canonical feedback machine at its seed entry. -/
def Lowered.iterateMachines {A B : Type} (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    Lowered B :=
  ⟨_, .inl seed.entry, seed.machine.iterateMachines (fun a => (body a).machine)
    (fun a => (body a).entry)⟩

/-- Compare exact typing derivations at every shared free and bound
environment. The two derivations may have different underlying terms. -/
def LoweringCongruent {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
    {β : BoundCtx SCType n} {t t' : LetParIter.Tm ν Instr n} {A : SCType}
    (d : Parallel.Derivation Instr Γ β t A) (e : Parallel.Derivation Instr Γ β t' A) : Prop :=
  ∀ γ ρ, (lower d γ ρ).MutuallySimulates (lower e γ ρ)

end Silmaril.Isotope.BrookesLetParIter.Divergence
