module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Defs
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs
public import Silmaril.Semantics.Brookes.Divergence.Context.Defs
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Assembly.Dispatcher
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.CanonicalSoundness.Context

/-! # Canonical SC soundness of exact generated LetParIter equations -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.CanonicalSoundness

open LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType}
variable {n : Nat} {β : BoundCtx SCType n} {a b : LetParIter.Tm ν Instr n} {A : SCType}
variable {da : Parallel.Derivation Instr Γ β a A} {db : Parallel.Derivation Instr Γ β b A}

/-- The exact canonical lowerings mutually simulate at every shared free and
bound environment. -/
theorem lower_sound (h : LetParIter.Equiv (⊥ : Bool) Γ da db) :
    LoweringCongruent da db :=
  GeneratedSpecialization.lower_sound Native.dispatcherRemainder h

/-- Both inclusions of completed open words with typed results, raw productive
prefix families, and raw visible prefixes followed by an infinite silent tail. -/
theorem observations (h : LetParIter.Equiv (⊥ : Bool) Γ da db)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    ((lower da γ ρ).machine.ObservationsLE (lower da γ ρ).entry
      (lower db γ ρ).machine (lower db γ ρ).entry) ∧
    ((lower db γ ρ).machine.ObservationsLE (lower db γ ρ).entry
      (lower da γ ρ).machine (lower da γ ρ).entry) :=
  GeneratedSpecialization.observations Native.dispatcherRemainder h γ ρ

/-- The same observations agree in every finite nesting of shared-store parallel
peers with fixed entries under the existing scheduler, which permits starvation. -/
theorem parallelEquivalent (h : LetParIter.Equiv (⊥ : Bool) Γ da db)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower da γ ρ).machine.ParallelEquivalent (lower da γ ρ).entry
      (lower db γ ρ).machine (lower db γ ρ).entry :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.CanonicalSoundness.parallelEquivalent
    (lower_sound h γ ρ)

end Silmaril.Isotope.BrookesLetParIter.Divergence.CanonicalSoundness
