module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Thms

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Isotope.LetParIter

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n k : Nat}
  {β : BoundCtx SCType n} {δ : BoundCtx SCType k}
  {σ : Fin n → LetParIter.Tm ν Instr k} {A B : SCType}

-- A pure substitution of the seed composes with an exact body equality.
example {t : LetParIter.Tm ν Instr n} {C : Type}
    (d : Parallel.Derivation Instr Γ β t A) (s : Subst (Γ := Γ) β δ σ)
    (hp : ∀ i, Parallel.Pure (⊥ : Bool) (σ i)) (γ : CtxDen Γ) (ρ : BoundDen δ)
    (left right : value A → Lowered (C ⊕ value A)) (body_eq : ∀ a, left a = right a) :
    ∃ ξ : BoundDen β, ((lower (Typing.bsubst s d) γ ρ).iterateMachines left).MutuallySimulates
      ((lower d γ ξ).iterateMachines right) := by
  obtain ⟨ξ, _, seed⟩ := lower_bsubst_pure d s hp γ ρ
  exact ⟨ξ, seed.iterateMachines (fun a => Lowered.MutuallySimulates.of_eq (body_eq a))⟩

-- The exact let-beta endpoints use the same relation as parallel congruence.
example {t : LetParIter.Tm ν Instr n} {u : LetParIter.Tm ν Instr (n + 1)} {C : Type}
    (da : Parallel.Derivation Instr Γ β t A) (db : Parallel.Derivation Instr Γ (.snoc β A) u B)
    (hp : Parallel.Pure (⊥ : Bool) t) (γ : CtxDen Γ) (ρ : BoundDen β) (peer : Lowered C) :
    ((lower (.let₁ da db) γ ρ).parallel peer).MutuallySimulates
      ((lower (Typing.instantiate db da) γ ρ).parallel peer) :=
  (lower_letBeta_pure da db hp γ ρ).parallel (Lowered.MutuallySimulates.refl peer)
