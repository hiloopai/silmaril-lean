module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Thms
public import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Client

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Client

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (Program overwrite)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Client
  (place old new prepared fresh_peer prepared_permit prepared_related)
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers
open Concurrent (PoolStep PoolSteps)

@[expose] def table (side : Bool) : Program := Loop.install (EmptyMain.program side) place new

@[expose] def initialPool (side : Bool) : Example18.Pool :=
  initial prepared EmptyMain.referent.location EmptyMain.referent.tag
    EmptyMain.fArg EmptyMain.gArg Loop.call side

theorem tables : CallTables (table true) (table false) EmptyMain.noWrites Eq Eq := by
  refine ⟨?_, EmptyMain.tables.f, EmptyMain.tables.g⟩
  intro name called source atSource
  have away : name ≠ "spin" := by rcases called with rfl | rfl <;> decide
  obtain ⟨target, atTarget, bodies⟩ :=
    EmptyMain.tables.related name called source (by simpa [table, Loop.install, away] using atSource)
  exact ⟨target, by simpa [table, Loop.install, away] using atTarget, bodies⟩

theorem adequate : Adequacy (table true) (table false) (initialPool true) (initialPool false) := by
  have wf := Allocation.state_with_cell_wf EmptyMain.prepared_initial.wfT fresh_peer old
  have root : RootReferent prepared EmptyMain.referent.location EmptyMain.referent.tag := ⟨rfl, Allocation.root 0, rfl, rfl⟩
  exact literal_adequacy (v := new) (w := new) prepared_related wf wf root root
    (fun v hv => ⟨v, hv, rfl⟩) (by simp [OwnersBelow, EmptyMain.owners])
    tables rfl rfl (fun _ no => no.elim) (fun _ no => no.elim) rfl
    ⟨prepared_permit, prepared_permit⟩ (show 2 ≠ 1 from by decide)
    (by simp [HeapletView.privateAt, EmptyMain.view]) (fun _ no => no.elim)
    rfl rfl rfl .dispatch

@[expose] def afterInit (side : Bool) : Source.Expr :=
  .letE (some "c") (.val [.callId prepared.nextCall])
    (Allocation.callBody (.var "c") EmptyMain.pointer EmptyMain.fArg EmptyMain.gArg side)

@[expose] def afterWrite (side : Bool) : Example18.Pool :=
  physical (afterInit side) Loop.discard (overwrite (Entry.initCall prepared) place.location new)

theorem write_during_entry (side : Bool) :
    PoolSteps (Scheduled.Step (table side)) (initialPool side) [0, 1, 1] (afterWrite side) ∧
    (initialPool side).state.heap (2, 0) = some (.integer 7) ∧
    (afterWrite side).state.heap (2, 0) = some (.integer 23) ∧
    (afterWrite side).threads[0]? = some (.inl (afterInit side)) := by
  have init : Scheduled.Step (table side) prepared
      (Allocation.entryExpr EmptyMain.pointer EmptyMain.fArg EmptyMain.gArg side)
      (.inl (afterInit side)) (Entry.initCall prepared) :=
    ⟨_, ⟨[.letRhs (some "c")
      (Allocation.callBody (.var "c") EmptyMain.pointer EmptyMain.fArg EmptyMain.gArg side)],
      _, _, rfl, rfl, .inl (.entry (.initCallIS _))⟩, rfl⟩
  have permit := PhaseScheduler.Peer.Reciprocal.preserve_permit (before := prepared) (after := Entry.initCall prepared)
    ⟨rfl, rfl⟩ prepared_permit
  refine ⟨.cons (.run (i := 0) rfl init) (.cons (.run (i := 1) rfl (Loop.dispatch rfl _))
    (.cons (.run (i := 1) rfl (Loop.store (v := new) permit.toPermit)) .refl)), rfl, ?_, rfl⟩
  have loc : place.location = (2, 0) := rfl
  have stored : new = .integer 23 := rfl
  simp [afterWrite, physical, overwrite, loc, stored]

/-- Use the literal theorem after the observed store to take another actual caller selection. -/
theorem resumes_after_write :
    ∃ last, PoolSteps (Scheduled.Step (table true)) (initialPool true) [0, 1, 1, 0] last := by
  obtain ⟨steps, _, _, atCaller⟩ := write_during_entry true
  obtain ⟨next, state, step⟩ := adequate.2.2 steps atCaller
  have selected := PoolStep.run atCaller step
  cases steps with
  | cons first rest =>
    cases rest with
    | cons second rest =>
      cases rest with
      | cons third empty =>
        cases empty
        exact ⟨_, .cons first (.cons second (.cons third (.cons selected .refl)))⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Client
