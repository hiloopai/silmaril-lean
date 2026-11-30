module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Substitution
import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms

/-! # Raw divergence transport for total silent SC substitution images -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Isotope.LetParIter

theorem Lowered.Simulates.observationsLE {C : Type} {p q : Lowered C} (h : p.Simulates q) :
    p.machine.ObservationsLE p.entry q.machine q.entry :=
  let ⟨sim, _, related⟩ := h; sim.observationsLE related

/-- A total silent machine and its immediate result simulate one another. -/
theorem Lowered.SilentReturn.mutuallySimulates_returning {C : Type} {p : Lowered C}
    {a : C} {steps : Nat} (h : p.SilentReturn a steps) :
    p.MutuallySimulates (Lowered.returning a) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.silentReturn_mutuallySimulates h

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n k : Nat}
  {β : BoundCtx SCType n} {δ : BoundCtx SCType k} {A B : SCType}

/-- Lift any bilateral image simulations that return the values prescribed by
the source environment through every constructor of the typed body. -/
theorem lower_bsubst_mutuallySimulates_of {t : LetParIter.Tm ν Instr n}
    {σ : Fin n → LetParIter.Tm ν Instr k}
    (d : Parallel.Derivation Instr Γ β t A) (s : Subst (Γ := Γ) β δ σ)
    (γ : CtxDen Γ) (ρ : BoundDen δ) (ξ : BoundDen β)
    (h : ∀ i, (lower (s i) γ ρ).MutuallySimulates (Lowered.returning (BoundDen.get ξ i))) :
    (lower (Typing.bsubst s d) γ ρ).MutuallySimulates (lower d γ ξ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.lower_bsubst_mutuallySimulates_of
    d s γ ρ ξ h

/-- Substituting images that each simulate their prescribed immediate result
in both directions agrees with lowering at the environment of those values. -/
theorem lower_bsubst_pullValue {t : LetParIter.Tm ν Instr n}
    {σ : Fin n → LetParIter.Tm ν Instr k}
    (d : Parallel.Derivation Instr Γ β t A) (s : Subst (Γ := Γ) β δ σ)
    (γ : CtxDen Γ) (ρ : BoundDen δ) (v : (i : Fin n) → value (β.get i))
    (h : ∀ i, (lower (s i) γ ρ).MutuallySimulates (Lowered.returning (v i))) :
    (lower (Typing.bsubst s d) γ ρ).MutuallySimulates (lower d γ (pullValue v)) := by
  exact lower_bsubst_mutuallySimulates_of d s γ ρ (pullValue v) fun i =>
    (get_envOf β v i).symm ▸ h i

/-- In any typed body, substituting total silent images gives the same
observations as supplying their values in the bound environment. -/
theorem lower_bsubst_mutuallySimulates {t : LetParIter.Tm ν Instr n}
    {σ : Fin n → LetParIter.Tm ν Instr k}
    (d : Parallel.Derivation Instr Γ β t A) (s : Subst (Γ := Γ) β δ σ)
    (γ : CtxDen Γ) (ρ : BoundDen δ) (ξ : BoundDen β)
    (hs : ∀ i, ∃ steps, (lower (s i) γ ρ).SilentReturn (BoundDen.get ξ i) steps) :
    (lower (Typing.bsubst s d) γ ρ).MutuallySimulates (lower d γ ξ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.lower_bsubst_mutuallySimulates
    d s γ ρ ξ hs

/-- Syntactically pure SC images determine a bound environment of values
and satisfy the ranked substitution comparison at that environment. -/
theorem lower_bsubst_pure {t : LetParIter.Tm ν Instr n} {σ : Fin n → LetParIter.Tm ν Instr k}
    (d : Parallel.Derivation Instr Γ β t A) (s : Subst (Γ := Γ) β δ σ)
    (hp : ∀ i, Parallel.Pure (⊥ : Bool) (σ i)) (γ : CtxDen Γ) (ρ : BoundDen δ) :
    ∃ ξ : BoundDen β, (∀ i, ∃ steps, (lower (s i) γ ρ).SilentReturn (BoundDen.get ξ i) steps) ∧
      (lower (Typing.bsubst s d) γ ρ).MutuallySimulates (lower d γ ξ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.lower_bsubst_pure
    d s hp γ ρ

/-- Canonical lowering validates let-beta when the right-hand side returns
a store-independent value after finitely many silent steps on every schedule. -/
theorem lower_letBeta_mutuallySimulates {t : LetParIter.Tm ν Instr n}
    {u : LetParIter.Tm ν Instr (n + 1)}
    (da : Parallel.Derivation Instr Γ β t A) (db : Parallel.Derivation Instr Γ (.snoc β A) u B)
    (γ : CtxDen Γ) (ρ : BoundDen β) {a : value A} {steps : Nat}
    (ha : (lower da γ ρ).SilentReturn a steps) :
    (lower (.let₁ da db) γ ρ).MutuallySimulates (lower (Typing.instantiate db da) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.lower_letBeta_mutuallySimulates
    da db γ ρ ha

/-- The syntactic purity guard in the generated SC let-beta equation supplies
the required total silent return certificate. -/
theorem lower_letBeta_pure {t : LetParIter.Tm ν Instr n} {u : LetParIter.Tm ν Instr (n + 1)}
    (da : Parallel.Derivation Instr Γ β t A) (db : Parallel.Derivation Instr Γ (.snoc β A) u B)
    (hp : Parallel.Pure (⊥ : Bool) t) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (.let₁ da db) γ ρ).MutuallySimulates (lower (Typing.instantiate db da) γ ρ) := by
  obtain ⟨a, _, ha⟩ := lower_pure da hp γ ρ
  exact lower_letBeta_mutuallySimulates da db γ ρ (a := a) ha

end Silmaril.Isotope.BrookesLetParIter.Divergence
