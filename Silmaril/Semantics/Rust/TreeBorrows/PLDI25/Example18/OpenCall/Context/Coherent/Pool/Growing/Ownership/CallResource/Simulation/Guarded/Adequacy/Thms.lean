module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.Finite

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy

open Iris Iris.BI

variable {GF : BundledGFunctors} {Phase : Type}
variable {targetStep sourceStep : Step} {world localResources post : Assertion GF Phase}
variable {observe : Observation}

local bi (IProp GF)

/-- Extract the source schedule and terminal observation or progress under the finite Iris budget. -/
theorem extract (terminal : Terminal targetStep observe)
    (projection : ∀ p, post p ⊢ ⌜observe p.slot p.target p.source⌝) (budget : Nat) :
    ⊢ (∀ p : Position Phase, Sim targetStep sourceStep world localResources post p -∗
      ∀ n : Nat, ∀ last : Example18.Pool,
      ⌜n ≤ budget ∧ Concurrent.PoolSteps targetStep p.target (List.replicate n p.slot) last⌝ -∗
      Input sourceStep world localResources p -∗
      Budget budget (iprop(⌜FiniteOutcome targetStep sourceStep observe p.slot p.source last⌝))) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.extract terminal projection budget

/-- Discharge the finite Iris budget from initialized input, allowing ghost names in the initial update. -/
theorem finite_allocated {Model : Type} {world localResources post : Model → Assertion GF Phase}
    {p : Position Phase} {n : Nat} {last : Example18.Pool}
    (terminal : Terminal targetStep observe)
    (projection : ∀ m p, post m p ⊢ ⌜observe p.slot p.target p.source⌝)
    (run : Concurrent.PoolSteps targetStep p.target (List.replicate n p.slot) last)
    (init : ⊢ |==> ∃ m : Model,
      Input sourceStep (world m) (localResources m) p ∗ Sim targetStep sourceStep (world m) (localResources m) (post m) p) :
    FiniteOutcome targetStep sourceStep observe p.slot p.source last :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.finite_allocated terminal projection run init

/-- Extract a source match from a fixed initialized world and simulation. -/
theorem finite_initialized {p : Position Phase} {n : Nat} {last : Example18.Pool}
    (terminal : Terminal targetStep observe)
    (projection : ∀ p, post p ⊢ ⌜observe p.slot p.target p.source⌝)
    (run : Concurrent.PoolSteps targetStep p.target (List.replicate n p.slot) last)
    (init : ⊢ |==> (Input sourceStep world localResources p ∗ Sim targetStep sourceStep world localResources post p)) :
    FiniteOutcome targetStep sourceStep observe p.slot p.source last :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.finite_initialized terminal projection run init

/-- A physical result thread has no selected step. -/
theorem returned_stuck {step : Step} {p next : Example18.Pool} {i : Nat} {value : Source.Result}
    (returned : p.threads[i]? = some (.inr value)) :
    ¬ Concurrent.PoolStep step p i next :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.returned_stuck returned

/-- A postcondition with actual returned slots is terminal. -/
theorem returns_terminal (step : Step) (related : OpenCall.ResultRel) : Terminal step (Returns related) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.returns_terminal step related

/-- At an actual returned target slot the finite outcome supplies a related source return. -/
theorem return_of_outcome {related : OpenCall.ResultRel} {i : Nat}
    {initial last : Example18.Pool} {vt : Source.Result}
    (outcome : FiniteOutcome targetStep sourceStep (Returns related) i initial last)
    (returned : last.threads[i]? = some (.inr vt)) :
    ∃ sourceEnd vs, Replay sourceStep i initial sourceEnd ∧
      sourceEnd.threads[i]? = some (.inr vs) ∧ related vt vs :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.return_of_outcome outcome returned

/-- Obtain a related physical source return after the actual target selections. -/
theorem return_initialized {p : Position Phase} {n : Nat} {last : Example18.Pool}
    {vt : Source.Result} {related : OpenCall.ResultRel}
    (projection : ∀ p, post p ⊢ ⌜Returns related p.slot p.target p.source⌝)
    (run : Concurrent.PoolSteps targetStep p.target (List.replicate n p.slot) last)
    (returned : last.threads[p.slot]? = some (.inr vt))
    (init : ⊢ |==> (Input sourceStep world localResources p ∗ Sim targetStep sourceStep world localResources post p)) :
    ∃ sourceEnd vs, Replay sourceStep p.slot p.source sourceEnd ∧
      sourceEnd.threads[p.slot]? = some (.inr vs) ∧ related vt vs :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.return_initialized projection run returned init

/-- Every step from a singleton pool schedules slot zero and preserves its length. -/
theorem singleton_schedule {step : Step} {p q : Example18.Pool} {schedule : List Nat}
    (one : p.threads.length = 1) (run : Concurrent.PoolSteps step p schedule q) :
    q.threads.length = 1 ∧ schedule = List.replicate schedule.length 0 :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.singleton_schedule one run

/-- For a singleton target pool, derive reachable target safety and all finite returns. -/
theorem singleton_adequacy {p : Position Phase} {related : OpenCall.ResultRel}
    (slot : p.slot = 0) (one : p.target.threads.length = 1)
    (projection : ∀ p, post p ⊢ ⌜Returns related p.slot p.target p.source⌝)
    (init : ⊢ |==> (Input sourceStep world localResources p ∗ Sim targetStep sourceStep world localResources post p)) :
    Concurrent.PoolSafe targetStep p.target ∧
      ∀ {schedule : List Nat} {last : Example18.Pool} {vt : Source.Result},
        Concurrent.PoolSteps targetStep p.target schedule last →
        last.threads[0]? = some (.inr vt) →
        ∃ sourceEnd vs, Replay sourceStep 0 p.source sourceEnd ∧
          sourceEnd.threads[0]? = some (.inr vs) ∧ related vt vs :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.singleton_adequacy slot one projection init

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy
