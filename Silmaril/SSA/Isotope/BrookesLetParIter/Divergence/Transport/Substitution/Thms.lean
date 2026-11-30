module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Purity
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Completed
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Returning

/-! # Total silent SC images and the finite projection of substitution -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Isotope.LetParIter
open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n k : Nat}
    {β : BoundCtx SCType n} {δ : BoundCtx SCType k} {A B : SCType}

theorem SilentReturn.noInfinite {X C : Type} {m : Machine Store X C} {a : C} {steps : Nat}
    {x : X} (h : SilentReturn m a steps x) (s : Store) :
    ¬ Nonempty (m.InfiniteRun x s) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.noInfinite h s

theorem SilentReturn.completed {X C : Type} {m : Machine Store X C} {a : C} {steps : Nat}
    {x : X} (h : SilentReturn m a steps x) : m.completed x = Behavior.ret a :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.completed h

/-- Every observation of a certified machine is admitted by any certified
machine with the same result, including an immediate return. -/
theorem SilentReturn.observationsLE {X Y C : Type} {p : Machine Store X C} {q : Machine Store Y C}
    {x : X} {y : Y} {a : C} {n k : Nat}
    (hp : SilentReturn p a n x) (hq : SilentReturn q a k y) : p.ObservationsLE x q y :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.observationsLE hp hq

/-- Every bottom-effect typed SC term has a store-independent bound on all
schedules and returns the same value on each schedule. -/
theorem lower_pure {t : LetParIter.Tm ν Instr n}
    (d : Parallel.Derivation Instr Γ β t A) (hp : Parallel.Pure (⊥ : Bool) t)
    (γ : CtxDen Γ) (ρ : BoundDen β) : ∃ a steps, (lower d γ ρ).SilentReturn a steps :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.lower_pure d hp γ ρ

/-- Images that lower to an immediate return give exact machine equality under
substitution, including all the control indices of the body. -/
theorem lower_bsubst_returning {t : LetParIter.Tm ν Instr n}
    {σ : Fin n → LetParIter.Tm ν Instr k}
    (d : Parallel.Derivation Instr Γ β t A) (s : Subst (Γ := Γ) β δ σ)
    (γ : CtxDen Γ) (ρ : BoundDen δ) (ξ : BoundDen β)
    (hs : ∀ i, lower (s i) γ ρ = Lowered.returning (BoundDen.get ξ i)) :
    lower (Typing.bsubst s d) γ ρ = lower d γ ξ :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.lower_bsubst_returning
    d s γ ρ ξ hs

/-- Substitution with total silent images preserves all completed open words
and typed results at the bound environment of their values. -/
theorem completed_lower_bsubst {t : LetParIter.Tm ν Instr n}
    {σ : Fin n → LetParIter.Tm ν Instr k}
    (d : Parallel.Derivation Instr Γ β t A) (s : Subst (Γ := Γ) β δ σ)
    (γ : CtxDen Γ) (ρ : BoundDen δ) (ξ : BoundDen β)
    (hs : ∀ i, ∃ steps, (lower (s i) γ ρ).SilentReturn (BoundDen.get ξ i) steps) :
    (lower (Typing.bsubst s d) γ ρ).completed = (lower d γ ξ).completed :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.completed_lower_bsubst
    d s γ ρ ξ hs

/-- A total silent right-hand side validates the finite projection of let-beta. -/
theorem completed_lower_letBeta {t : LetParIter.Tm ν Instr n} {u : LetParIter.Tm ν Instr (n + 1)}
    (da : Parallel.Derivation Instr Γ β t A)
    (db : Parallel.Derivation Instr Γ (.snoc β A) u B)
    (γ : CtxDen Γ) (ρ : BoundDen β) {a : value A} {steps : Nat}
    (ha : (lower da γ ρ).SilentReturn a steps) :
    (lower (.let₁ da db) γ ρ).completed = (lower (Typing.instantiate db da) γ ρ).completed :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.completed_lower_letBeta
    da db γ ρ ha

end Silmaril.Isotope.BrookesLetParIter.Divergence
