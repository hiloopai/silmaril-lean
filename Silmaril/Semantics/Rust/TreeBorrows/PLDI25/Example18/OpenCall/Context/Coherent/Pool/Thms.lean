module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Lift

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool

open OpenCall (Program ResultRel)
open Concurrent (RankedPoolSimulation PoolStep PoolSteps PoolSafe FairDiverges)

variable {target source : Program} {observe : ResultRel}
variable {slots : Nat → Component target source observe}

/-- Match any actual selected slot and transport the rank bounds for every omitted slot. -/
theorem selected (compat : Compatible slots)
    {r : Nat → Nat} {t s t' : Pool} {i : Nat} (held : Related slots r t s)
    (actual : PoolStep (Entry.Scheduled.Step target) t i t') :
    ∃ n r' s', PoolSteps (Entry.Scheduled.Step source) s (List.replicate n i) s' ∧ Related slots r' t' s' ∧
      ∀ j, j ∉ List.replicate n i → r' j ≤ r j ∧ (j = i → r' j < r j) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.selected compat held actual

/-- Compile the compatible components into the existing fixed-pool scheduler interface. -/
def simulation (compat : Compatible slots) :
    RankedPoolSimulation (Entry.Scheduled.Step target) (Entry.Scheduled.Step source) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.simulation compat

/-- Run the actual source completion and retain every unselected slot. -/
theorem finish (compat : Compatible slots) : (simulation compat).Finish observe :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.finish compat

/-- Safety, finite observations and fair divergence on the original fixed physical pools. -/
theorem adequacy (compat : Compatible slots) {r : Nat → Nat} {t s : Pool}
    (held : Related slots r t s) :
    (FairDiverges (Entry.Scheduled.Step target) t → FairDiverges (Entry.Scheduled.Step source) s) ∧
    (∀ {schedule : List Nat} {last : Pool} {i : Nat} {v : Source.Result},
      PoolSteps (Entry.Scheduled.Step target) t schedule last → last.threads[i]? = some (.inr v) →
      ∃ schedule' last' w, PoolSteps (Entry.Scheduled.Step source) s schedule' last' ∧
        last'.threads[i]? = some (.inr w) ∧ observe v w) ∧ PoolSafe (Entry.Scheduled.Step target) t :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.adequacy compat held

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool
