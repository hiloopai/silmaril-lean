module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Client

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing

open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Client
  (entry model table place old new interleaved_client)
open PhaseScheduler (afterFree)
open Entry.Interleaved.FinitePools.Readers
open Concurrent (PoolSteps FairDiverges)

example :
    ∃ (b : Block) (t s : Sparse.State) (middle : Example18.Pool) (final : Sparse.State),
      let m := model b
      let target := physical m.restGT Loop.call t
      let source := physical m.restGS Loop.call s
      PoolSteps (Entry.Scheduled.Step table) (entry true) (List.replicate 20 0) target ∧
      PoolSteps (Entry.Scheduled.Step table) (entry false) (List.replicate 20 0) source ∧
      t.heap place.location = some old ∧
      PoolSteps (Entry.Scheduled.Step table) target [1, 0, 1] middle ∧
      middle.threads[0]? = some (.inl (afterFree m.call)) ∧ middle.state.heap place.location = some new ∧
      PoolSteps (Entry.Scheduled.Step table) middle [1, 0, 0, 0] (Loop.parked final) ∧
      FairDiverges (Entry.Scheduled.Step table) target ∧ FairDiverges (Entry.Scheduled.Step table) source ∧
      ∃ schedule last, PoolSteps (Entry.Scheduled.Step table) source schedule last ∧
        last.threads[0]? = some (.inr (.val [])) :=
  interleaved_client

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing
