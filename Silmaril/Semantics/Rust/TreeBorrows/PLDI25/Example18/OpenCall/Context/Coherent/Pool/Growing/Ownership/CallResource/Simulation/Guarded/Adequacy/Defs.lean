module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy

open Iris Iris.BI

/-- One initial basic update, followed by one later and a basic update
per unit of the finite target budget. -/
def modalities : Nat → List UPred.Modality
  | 0 => [.bupd]
  | n + 1 => .bupd :: .later :: modalities n

abbrev Budget {GF : BundledGFunctors} (n : Nat) (P : IProp GF) : IProp GF :=
  UPred.Modality.denoteAll (modalities n) P

abbrev Observation := Nat → Example18.Pool → Example18.Pool → Prop

/-- The terminal postcondition must certify a target endpoint with no
further selection at the simulated slot. -/
def Terminal (targetStep : Step) (observe : Observation) : Prop :=
  ∀ {slot t s next}, observe slot t s → ¬ Concurrent.PoolStep targetStep t slot next

/-- A source endpoint after finitely many selections at the simulated slot.
At the actual target endpoint there is a next selection or a terminal observation. -/
def FiniteOutcome (targetStep sourceStep : Step) (observe : Observation)
    (slot : Nat) (source targetEnd : Example18.Pool) : Prop :=
  ∃ sourceEnd, Replay sourceStep slot source sourceEnd ∧
    ((∃ next, Concurrent.PoolStep targetStep targetEnd slot next) ∨ observe slot targetEnd sourceEnd)

/-- The pure projection of a return postcondition. -/
def Returns (related : OpenCall.ResultRel) : Observation :=
  fun slot t s => ∃ vt vs, t.threads[slot]? = some (.inr vt) ∧
    s.threads[slot]? = some (.inr vs) ∧ related vt vs

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy
