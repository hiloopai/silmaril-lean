module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization.Defs
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSoundness.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization.Rules

/-! # Conditional specialization to canonical Brookes observations -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization

open LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType}
variable {n : Nat} {β : BoundCtx SCType n} {a b : LetParIter.Tm ν Instr n} {A : SCType}
variable {da : Parallel.Derivation Instr Γ β a A} {db : Parallel.Derivation Instr Γ β b A}

/-- Assemble the ranked-simulation dispatcher rules given the remaining typed generators. -/
theorem rules (remaining : Remainder Γ) :
    GeneratedSoundness.Rules Lowered.MutuallySimulates Γ :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization.rules remaining

/-- A completed rule record gives mutual simulation at both exact canonical entries. -/
theorem lower_sound (remaining : Remainder Γ) (h : LetParIter.Equiv (⊥ : Bool) Γ da db) :
    LoweringCongruent da db :=
  fun γ ρ => GeneratedSoundness.sound (rules remaining) h γ ρ

/-- Project both inclusions on completed open words, productive prefix families,
and silent divergence from the canonical lowered entries. -/
theorem observations (remaining : Remainder Γ) (h : LetParIter.Equiv (⊥ : Bool) Γ da db)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    ((lower da γ ρ).machine.ObservationsLE (lower da γ ρ).entry
      (lower db γ ρ).machine (lower db γ ρ).entry) ∧
    ((lower db γ ρ).machine.ObservationsLE (lower db γ ρ).entry
      (lower da γ ρ).machine (lower da γ ρ).entry) :=
  (lower_sound remaining h).observations γ ρ

end Silmaril.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization
