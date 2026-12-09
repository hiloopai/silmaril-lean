module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Physical
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example
open OpenCall (callExpr)
open Source

private theorem main_lookup : program "main" = some main := by
  rfl

/-- The nine-step prefix uses `main` only. Its final f call is left as the
running expression in `ready`, so no f lookup occurs in the prefix. -/
theorem prologue :
    Source.Steps (Entry.Allocation.Head program) 9 (callExpr "main" (.val [.poison]))
      Sparse.empty (atF publicArg.toExpr) protectedState := by
  have dispatch : Source.PrimStep (Entry.Allocation.Head program)
      (callExpr "main" (.val [.poison])) Sparse.empty mainBody Sparse.empty [] := by
    have applied : main.apply (.val [.poison]) = mainBody := by
      simp [OpenCall.Function.apply, main, mainBody, atF, Expr.subst]
    rw [← applied]
    exact ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.callPS main_lookup)))⟩
  exact ⟨_, _, dispatch, Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.body_trace program⟩

theorem entry_prefix :
    Entry.Scheduled.Prefix program 9
      (.inl (callExpr "main" (.val [.poison])), Sparse.empty)
      (.inl (atF publicArg.toExpr), protectedState) :=
  Entry.Scheduled.of_steps prologue rfl

theorem reach_ready :
    Concurrent.PoolSteps (Entry.Scheduled.Step program) Combined.start (List.replicate 9 0) Combined.ready :=
  Entry.Scheduled.prefix_run entry_prefix

/-- The combined table retains the checked f lookup used by the suffix. -/
theorem f_lookup : program "f" = Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.denote Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.table "f" := by
  rfl

theorem main_lookup_agreement : program "main" = some main := main_lookup

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined
