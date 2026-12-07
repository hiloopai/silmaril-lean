module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined.Transfer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined

abbrev OldProgram := Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.denote
  Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.table

private theorem atStore_safe : Concurrent.PoolSafe (Activation.Step OldProgram) atStore := by
  intro schedule last run i e found
  have first : Concurrent.PoolStep (Activation.Step OldProgram) pointerStart 0 atStore :=
    pointer_dispatch_iff.mpr ⟨rfl, rfl⟩
  exact pointer_safe (.cons first run) found

private theorem atStore_canonical : Canonical atStore 0 := by
  intro e found
  change some (Sum.inl writeCode) = some (Sum.inl e) at found
  cases Option.some.inj found
  rfl

theorem old_framed_atStore_step_iff {q : Example18.Pool} {i : Nat} :
    Concurrent.PoolStep (Entry.Scheduled.Step OldProgram)
      (fillPool [callerFrame] 0 atStore) i q ↔
      i = 0 ∧ q = fillPool [callerFrame] 0 discard := by
  constructor
  · intro step
    have ibound : i < (fillPool [callerFrame] 0 atStore).threads.length := by
      cases step with
      | run lookup _ => exact (List.getElem?_eq_some_iff.mp lookup).1
    have i0 : i = 0 := by
      have : i < 1 := by simpa [fillPool, atStore,
        Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.singleton] using ibound
      exact Nat.lt_one_iff.mp this
    obtain ⟨r, inner, shape⟩ := framed_active_step rfl rfl atStore_canonical atStore_safe step
    obtain ⟨hidx, hnext⟩ := store_iff.mp inner
    exact ⟨i0, hnext ▸ shape⟩
  · rintro ⟨rfl, rfl⟩
    have inner : Concurrent.PoolStep (Activation.Step OldProgram) atStore 0 discard :=
      store_iff.mpr ⟨rfl, rfl⟩
    have lifted := Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.fill_step
      (frames := [callerFrame]) (i := 0) inner
    cases lifted with
    | run found leaf =>
      exact .run found
        (_root_.Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.of_activation leaf)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined
