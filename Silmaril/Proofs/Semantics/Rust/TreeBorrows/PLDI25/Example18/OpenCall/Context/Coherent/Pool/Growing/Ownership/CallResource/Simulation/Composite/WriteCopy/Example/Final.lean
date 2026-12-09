module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Physical

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example

private theorem singleton_lookup {a b : Example18.Thread} {i : Nat}
    (lookup : [a][i]? = some b) : i = 0 ∧ a = b := by
  cases i with
  | zero => exact ⟨rfl, Option.some.inj lookup⟩
  | succ i => simp at lookup

/-- The only scheduled transition from the concrete framed done pool is
the caller's final let/bind. -/
theorem final_bind_iff {i : Nat} {next : Example18.Pool} :
    Concurrent.PoolStep (Entry.Scheduled.Step (Program.denote table))
      (fillPool [callerFrame] 0 done) i next ↔
      i = 0 ∧ next = done := by
  have shape :
      (fillPool [callerFrame] 0 done).threads[0]? =
        some (.inl (.letE callerFrame.binder (.val [.integer 0]) callerFrame.tail)) := by
    rw [Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.lookup_here]
    rfl
  have ready : Concurrent.Reducible (Activation.Step (Program.denote table))
      (fillPool [callerFrame] 0 done).state
      (.letE callerFrame.binder (.val [.integer 0]) callerFrame.tail) := by
    exact ⟨_, _, (Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.result_let_step_iff
      (program := Program.denote table) (s := (fillPool [callerFrame] 0 done).state)
      (s' := (fillPool [callerFrame] 0 done).state) (binder := callerFrame.binder)
      (rest := callerFrame.tail) (r := .val [.integer 0])
      (next := asThread (callerFrame.tail.bindResult callerFrame.binder (.val [.integer 0])))).mpr ⟨rfl, rfl⟩⟩
  constructor
  · intro step
    cases step with
    | run lookup edge =>
      rename_i nextThread nextState
      have bound : i < (fillPool [callerFrame] 0 done).threads.length :=
        (List.getElem?_eq_some_iff.mp lookup).1
      have idx : i = 0 := by
        simpa [fillPool, done] using (Nat.lt_one_iff.mp (by simpa [fillPool, done] using bound))
      subst i
      have same := Option.some.inj (lookup.symm.trans shape)
      cases same
      have active0 := (Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.activation_step_iff ready).mp edge
      have active := by
        simpa [Result.toExpr] using active0
      change Activation.Step (Program.denote table)
        (fillPool [callerFrame] 0 done).state
        (.letE callerFrame.binder (Result.toExpr (.val [.integer 0])) callerFrame.tail)
        nextThread nextState at active
      have endpoint := (Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.result_let_step_iff
        (program := Program.denote table) (s := (fillPool [callerFrame] 0 done).state)
        (s' := nextState) (binder := callerFrame.binder) (rest := callerFrame.tail)
        (r := .val [.integer 0]) (next := nextThread)).mp active
      simp [callerFrame, Expr.bindResult, Expr.subst, Result.toExpr, asThread] at endpoint
      have threadEq := endpoint.1
      have stateEq := endpoint.2
      subst nextThread
      subst nextState
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    have active := (Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.result_let_step_iff
      (program := Program.denote table) (s := (fillPool [callerFrame] 0 done).state)
      (s' := (fillPool [callerFrame] 0 done).state) (binder := callerFrame.binder)
      (rest := callerFrame.tail) (r := .val [.integer 0])
      (next := .inr (.val [.integer 0]))).mpr
      ⟨by simp [callerFrame, Expr.bindResult, Expr.subst, Result.toExpr, asThread, Expr.toResult], rfl⟩
    have active' := by
      simpa [Result.toExpr] using active
    exact .run shape ((Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.activation_step_iff ready).mpr active')


private theorem no_running_done_lookup {i : Nat} {e : Source.Expr}
    (lookup : ([.inr (.val [Sparse.Scalar.integer 0])] : List Example18.Thread)[i]? = some (.inl e)) : False := by
  have bound := (List.getElem?_eq_some_iff.mp lookup).1
  have index : i = 0 := Nat.lt_one_iff.mp (by simpa using bound)
  subst i
  simp at lookup

private theorem no_run_from_done {schedule : List Nat} {last : Example18.Pool}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step (Program.denote table))
      done schedule last) : schedule = [] ∧ last = done := by
  cases run with
  | refl => exact ⟨rfl, rfl⟩
  | cons first _ =>
    cases first with
    | run lookup _ =>
      exact (no_running_done_lookup (by simpa [done] using lookup)).elim

/-- Every returning scheduled run from the concrete framed done pool consumes
exactly the final caller bind, then has no further running transition. -/
theorem framed_done_return {schedule : List Nat} {last : Example18.Pool}
    {value : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step (Program.denote table))
      (fillPool [callerFrame] 0 done) schedule last)
    (returned : last.threads[0]? = some (.inr value)) :
    schedule = [0] ∧ last = done ∧ value = .val [.integer 0] := by
  cases run with
  | refl => simp [fillPool, done, fillThread, Let.wrap, callerFrame] at returned
  | cons first tail =>
    obtain ⟨rfl, rfl⟩ := final_bind_iff.mp first
    obtain ⟨rfl, rfl⟩ := no_run_from_done tail
    simp [done] at returned
    exact ⟨rfl, rfl, returned.symm⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example
