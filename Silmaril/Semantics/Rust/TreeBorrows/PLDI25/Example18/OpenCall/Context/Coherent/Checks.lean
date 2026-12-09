module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Cycle

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent

open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Cycle
  (simulation targetStream initial program place recursive_stores_fair administrative_stutter recursive_fair_divergence)

/-- Actual recursive dispatch and stores give both physical runs and recurring public bytes. -/
example :
    ∃ matched : Match simulation targetStream initial 0,
      Nonempty (Reblocked matched) ∧
      Concurrent.FairDiverges (Entry.Scheduled.Step (program true)) initial.pool ∧
      ∀ round, (matched.sourceAt (7 * round + 3)).2.heap place.location = some (.integer 6) ∧
        (matched.sourceAt (7 * round + 7)).2.heap place.location = some (.integer 5) :=
  recursive_stores_fair

/-- The administrative selection has a zero-step physical source trace and a rank drop. -/
example :
    simulation.related 1 (targetStream.point 1) (targetStream.point 2) ∧
    Edge (program true) (targetStream.point 1) (targetStream.point 2) ∧
    Trace (program false) 0 (targetStream.point 2) (targetStream.point 2) ∧
    simulation.related 0 (targetStream.point 2) (targetStream.point 2) :=
  administrative_stutter

/-- The original scheduler has a fair run on each side. -/
example :
    Concurrent.FairDiverges (Entry.Scheduled.Step (program true)) initial.pool ∧
    Concurrent.FairDiverges (Entry.Scheduled.Step (program false)) initial.pool :=
  recursive_fair_divergence

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
