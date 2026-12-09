module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Delayed
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Nested
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.ReplayClient
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Checks
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Client
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Client
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.Client
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Client
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Client
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Client
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.Thms

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing

open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Client (program)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Delayed
  (initial born childCode childResult asynchronous_birth)
open Entry.Interleaved.FinitePools
open Entry.Interleaved.FinitePools.Fork

example :
    Fork.Step (program true) (initial true) 1 [childCode true] (born true) ∧
    Fork.Step (program false) (initial false) 1 [childCode false] (born false) ∧
    (born true).threads[2]? = some (.inr childResult) ∧ activeAt (born false) 2 ∧
    (∃ matched : Fair.Run (program false) (born false), matched.Fair ∧
      2 ∈ matched.schedule 0 ∧ (matched.pool 1).threads[2]? = some (.inr childResult)) ∧
    (∃ matched : Fair.Run (program false) (initial false), matched.Fair) :=
  asynchronous_birth

section

open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Nested
  (child grandchild nested parked checked_execution observes_grandchild)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Nested
  renaming born → firstChild, initial → nestedInitial

example :
    Fork.Step (program true) (nestedInitial true) 1 [child true] (firstChild true) ∧
    Fork.Step (program false) (nestedInitial false) 1 [child false] (firstChild false) ∧
    Fork.Step (program true) (firstChild true) 2 [grandchild true] (nested true) ∧
    Fork.Step (program false) (firstChild false) 2 [grandchild false] (nested false) ∧
    Finite.Steps (program true) (nested true) [0, 0, 1, 1, 2, 1, 0, 0] parked ∧
    (parked.threads[4]? = some (.inr (.val [.integer 59]))) ∧
    (∃ matched : Fair.Run (program false) (nestedInitial false), matched.Fair) :=
  checked_execution

example :
    ∃ js last, Finite.Steps (program false) (nestedInitial false) js last ∧
      last.threads[3]? = some (.inr (.val [.integer 53])) :=
  observes_grandchild

end

section

open Ownership (AssignedWithin LocalByte)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.ReplayClient (checked_execution view owners)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.ReplayClient renaming initial → replayInitial, table → replayTable

example :
    ∃ ready t s,
      Concurrent.PoolSteps (Entry.Scheduled.Step replayTable) (replayInitial false) [2, 2] ready ∧
      ready.threads.length = 3 ∧
      ready.state.heap (1, 0) = some (.integer 7) ∧ ready.state.heap (2, 0) = some (.integer 22) ∧
      Finite.Steps replayTable (replayInitial true) [2, 1, 0] t ∧
      Finite.Steps replayTable (replayInitial false) [2, 2, 2, 1, 1, 1, 0] s ∧
      t.state.heap (1, 0) = some (.integer 7) ∧ t.state.heap (2, 0) = some (.integer 8) ∧
      s.state.heap (1, 0) = some (.integer 21) ∧ s.state.heap (2, 0) = some (.integer 22) ∧
      s.threads[0]? = some (.inr (.val [.integer 0])) ∧
      s.threads[3]? = some (.inr (.val [.integer 12])) ∧
      s.threads[4]? = some (.inr (.val [.integer 11])) ∧
      StateRel Eq view owners t.state s.state ∧
      ∃ born transferred,
        Fork.Step replayTable ready 2 [.val [.integer 12]] born ∧ AssignedWithin transferred born ∧
        LocalByte view transferred 3 2 1 (.integer 22) born.state ∧
        LocalByte view transferred 1 1 0 (.integer 7) born.state :=
  checked_execution

end

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing
