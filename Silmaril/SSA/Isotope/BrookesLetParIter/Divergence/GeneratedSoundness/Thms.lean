module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSoundness.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSoundness.Dispatch
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Thms

/-! # Conditional soundness of generated equations on canonical SC machines -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.GeneratedSoundness

open LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType}
variable {n : Nat} {β : BoundCtx SCType n} {a b : LetParIter.Tm ν Instr n} {A : SCType}
variable {da : Parallel.Derivation Instr Γ β a A} {db : Parallel.Derivation Instr Γ β b A}

/-- Every generated equation relates its canonical lowerings at every free and
bound environment, provided the semantic relation satisfies the local rules. -/
theorem sound {R : LoweredRelation} (rules : Rules R Γ)
    (h : LetParIter.Equiv (⊥ : Bool) Γ da db) (γ : CtxDen Γ) (ρ : BoundDen β) :
    Related R γ ρ da db :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSoundness.sound rules h γ ρ

/-- With the completed-word relation, the same canonical endpoints agree
unconditionally by the finite projection and existing SC soundness. -/
theorem completed_sound (h : LetParIter.Equiv (⊥ : Bool) Γ da db)
    (γ : CtxDen Γ) (ρ : BoundDen β) : Related CompletedEq γ ρ da db := by
  simpa only [Related, CompletedEq, completed_lower] using BrookesLetParIter.sound h γ ρ

end Silmaril.Isotope.BrookesLetParIter.Divergence.GeneratedSoundness
