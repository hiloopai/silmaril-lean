module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Client

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool

open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Client
  (program initial interleaved_client)

example :
    ∃ run : Concurrent.ScheduledRun (Entry.Scheduled.Step (program true)) initial, run.Fair ∧
      (∃ remaining, run.schedule 0 = 1 :: 0 :: 1 :: List.replicate remaining 0) ∧
      (run.pool 1).threads[0]? = some (.inr (.val [.integer 42])) ∧ (run.pool 1).Active 1 ∧
      Concurrent.FairDiverges (Entry.Scheduled.Step (program false)) initial ∧
      ∃ schedule last, Concurrent.PoolSteps (Entry.Scheduled.Step (program false)) initial schedule last ∧
        last.threads[0]? = some (.inr (.val [.integer 42])) :=
  interleaved_client

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool
