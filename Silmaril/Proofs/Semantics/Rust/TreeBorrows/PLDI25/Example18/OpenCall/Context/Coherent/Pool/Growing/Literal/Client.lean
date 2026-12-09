module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
public import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Client
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Client

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal.Client

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program seq)
open Example18.OpenCall.Context (allocation_step)
open Example18.OpenCall.Context.Coherent (bind_edge)
open Example18.OpenCall.Context.Coherent.Pool.Growing
open Example18.OpenCall.Context.Coherent.Pool.Growing.Literal
open Example18.OpenCall.Context.Whole
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Client
  (place old new prepared fresh_peer prepared_permit prepared_related)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Client
  (table initialPool afterWrite afterInit tables write_during_entry)
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork

@[expose] def parentResult : Source.Result := .val [.integer 31]
@[expose] def childResult : Source.Result := .val [.integer 47]

def initial (side : Bool) : Example18.Pool := withFork (initialPool side) parentResult childResult

theorem adequate : Adequacy (table true) (table false) Eq (initial true) (initial false) := by
  have wf := Allocation.state_with_cell_wf EmptyMain.prepared_initial.wfT fresh_peer old
  have root : RootReferent prepared EmptyMain.referent.location EmptyMain.referent.tag :=
    ⟨rfl, Allocation.root 0, rfl, rfl⟩
  exact literal_adequacy (p := place) (v := new) (w := new) prepared_related wf wf root root
    (fun v hv => ⟨v, hv, rfl⟩) (by simp [OwnersBelow, EmptyMain.owners])
    tables rfl rfl (fun _ no => no.elim) (fun _ no => no.elim) rfl
    ⟨prepared_permit, prepared_permit⟩ (show 2 ≠ 1 from by decide)
    (by simp [HeapletView.privateAt, EmptyMain.view]) (fun _ no => no.elim)
    rfl rfl rfl .dispatch parentResult childResult

private theorem carry_pending {program : Program} {t q : Example18.Pool} {schedule : List Nat}
    (actual : Concurrent.PoolSteps (Entry.Scheduled.Step program) t schedule q) :
    Finite.Steps program (withFork t parentResult childResult) schedule (withFork q parentResult childResult) := by
  induction actual with
  | refl => exact .refl
  | @cons pool _ _ i _ edge _ ih =>
    cases edge with
    | @run e next state found step =>
      have bound := (List.getElem?_eq_some_iff.mp found).1
      have lookup : (withFork pool parentResult childResult).threads[i]? = some (.inl e) := by
        rw [withFork, List.getElem?_append_left bound]
        exact found
      have replacing : (withFork pool parentResult childResult).replace i next state =
          withFork (pool.replace i next state) parentResult childResult := by
        simp [withFork, Concurrent.Pool.replace, bound]
      have selected := Concurrent.PoolStep.run lookup step
      rw [replacing] at selected
      exact .cons (empty_step_iff.mpr selected) ih

private theorem discard {program : Program} {pool : Example18.Pool} {i : Nat} {r : Source.Result}
    (found : pool.threads[i]? = some (.inl (childCode r))) :
    Fork.Step program pool i [] (pool.replace i (.inr r) pool.state) := by
  have step := allocation_step (bind_edge (program := program) none (.val [.poison]) r.toExpr pool.state)
  have result : asThread r.toExpr = .inr r := by cases r <;> rfl
  exact empty_step_iff.mpr (.run found ⟨_, step, result.symm⟩)

theorem interleaved_birth (side : Bool) :
    ∃ born last, Finite.Steps (table side) (initial side) [0, 1, 1, 2] born ∧
      born.state.heap (2, 0) = some (.integer 23) ∧
      born.threads[0]? = some (.inl (afterInit side)) ∧
      born.threads[3]? = some (.inl (childCode childResult)) ∧
      Finite.Steps (table side) born [3, 2] last ∧
      last.threads[2]? = some (.inr parentResult) ∧ last.threads[3]? = some (.inr childResult) := by
  obtain ⟨entry, _, memory, _⟩ := write_during_entry side
  let pre := withFork (afterWrite side) parentResult childResult
  let born := replaceAndAppend pre 2 (.inl (childCode parentResult)) pre.state [childCode childResult]
  have first : Finite.Steps (table side) (initial side) [0, 1, 1] pre := carry_pending entry
  have spawn : Fork.Step (table side) pre 2 [childCode childResult] born := fork_selected rfl
  have before : Finite.Steps (table side) (initial side) ([0, 1, 1] ++ [2]) born :=
    Finite.append first (.cons spawn .refl)
  let afterChild := born.replace 3 (.inr childResult) born.state
  let final := afterChild.replace 2 (.inr parentResult) afterChild.state
  have steps : Finite.Steps (table side) born [3, 2] final := .cons (discard rfl) (.cons (discard rfl) .refl)
  exact ⟨born, final, before, memory, rfl, rfl, steps, rfl, rfl⟩

theorem observes_child :
    ∃ js last, Finite.Steps (table false) (initial false) js last ∧
      last.threads[3]? = some (.inr childResult) := by
  obtain ⟨_, _, pre, _, _, _, tail, _, seen⟩ := interleaved_birth true
  obtain ⟨js, last, _, run, result, rfl⟩ := adequate.2.1 (Finite.append pre tail) seen
  exact ⟨js, last, run, result⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal.Client
