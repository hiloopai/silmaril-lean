module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.ReplayClient

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program overwrite seq)
open ProtectedWrite (SparseTreeEqual)
open ProtectorEnd (BlockEqual)
open Example18.OpenCall.Context.Whole.EmptyMain (prepared_initial)
open Example18.OpenCall.Context.Coherent.Pool (Compatible)
open Example18.OpenCall.Context.Coherent.Pool.Growing
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership

private def place (i : Nat) : Sparse.Place := ⟨(i, 0), i - 1, 1⟩
private def value (i : Nat) : Sparse.Scalar := .integer (20 + i)
private def result (i : Nat) : Source.Result := .val [.integer i]
private def poison : Source.Result := .val [.poison]
private def done (i : Nat) : Source.Expr := seq poison.toExpr (result i).toExpr
private def forkCode (i : Nat) : Source.Expr := seq (.fork (result (10 + i)).toExpr) (result i).toExpr
private def writeCode (i : Nat) : Source.Expr := seq (Callee.store (place i) (value i)) (forkCode i)

def table : Program := fun _ => none

private def rootState := Entry.Allocation.withCell Sparse.empty 1 (.integer 7)

private def prepared := Entry.Allocation.withCell rootState 2 (.integer 8)

private def writeAt (i : Nat) (s : Sparse.State) := overwrite s (place i).location (value i)

private def assigned : Assignment
  | 1 => some 1
  | 2 => some 2
  | _ => none

def view : HeapletView :=
  ⟨fun l => (assigned l.1).isSome = true ∧ l.2 = 0, fun _ _ => False⟩

def owners : CallMap := fun _ => none

private def slots := Ownership.slots table table Eq view owners assigned

private theorem compatible : Compatible slots := Ownership.compatible

private theorem owned_one : LocalByte view assigned 1 1 0 (.integer 7) prepared :=
  ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

private theorem owned_two : LocalByte view assigned 2 2 1 (.integer 8) prepared :=
  ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

private theorem prepared_wf : Source.StateWF prepared := by
  have rooted : overwrite OpenCall.Context.Whole.EmptyMain.prepared (1, 0) (.integer 7) = rootState := by
    simp [OpenCall.Context.Whole.EmptyMain.prepared, rootState, overwrite, Entry.Allocation.withCell]
    funext loc
    by_cases atRoot : loc = (1, 0) <;> simp [atRoot]
  have wf := OpenCall.overwrite_wf (loc := (1, 0)) (value := .integer 7) prepared_initial.wfS rfl
  rw [rooted] at wf
  apply Entry.Allocation.state_with_cell_wf wf
  refine ⟨?_, .inr ⟨(1, 0), rfl, rfl⟩⟩
  intro loc present
  by_cases atRoot : loc = (1, 0)
  · cases atRoot
    decide
  · simp [rootState, Entry.Allocation.withCell, Sparse.empty, atRoot] at present

private theorem root_equal (tag : Sparse.NumericTag) :
    SparseTreeEqual prepared.calls .forwards [Entry.Allocation.root tag] [Entry.Allocation.root tag] := by
  intro off
  refine ⟨rfl, ?_⟩
  intro a ha b hb _
  rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
  exact ⟨rfl, .refl _⟩

private theorem prepared_related : StateRel Eq view owners prepared prepared := by
  refine ⟨fun _ => rfl, ?_, rfl, rfl, rfl, fun _ _ => .inl (fun v hv => ⟨v, hv, rfl⟩), ?_, ?_⟩
  · intro b
    by_cases one : b = 1
    · subst b
      exact root_equal 0
    · by_cases two : b = 2
      · subst b
        exact root_equal 1
      · simp [BlockEqual, prepared, rootState, Entry.Allocation.withCell, Sparse.empty, replaceBlock, one, two]
  · simp [owners]
  · simp [CallMap.uniqueOwner, owners]

private theorem fork_at {i : Nat} {old : Sparse.Scalar}
    (held : LocalByte view assigned i i (i - 1) old prepared) :
    At slots 3 i i prepared prepared (asThread (forkCode i)) (asThread (writeCode i)) :=
  certify_owned_fork (value := value i) prepared_related prepared_wf held
    (fun related wf _ => Ownership.result_at (result i) related wf)
    (fun _ => i + 4) (fun related wf _ _ => Ownership.result_at (result (10 + i)) related wf)

def initial (target : Bool) : Example18.Pool :=
  ⟨[asThread (done 0), asThread (if target then forkCode 1 else writeCode 1),
    asThread (if target then forkCode 2 else writeCode 2)], prepared⟩

private theorem seed : Related slots id (initial true) (initial false) := by
  refine ⟨rfl, ?_⟩
  intro i a b atT atS
  match i with
  | 0 =>
    cases Option.some.inj atT
    cases Option.some.inj atS
    exact .discard poison poison (Ownership.result_at (result 0) prepared_related prepared_wf)
  | 1 =>
    cases Option.some.inj atT
    cases Option.some.inj atS
    exact fork_at owned_one
  | 2 =>
    cases Option.some.inj atT
    cases Option.some.inj atS
    exact fork_at owned_two
  | _ + 3 => simp [initial] at atT

private def firstT := replaceAndAppend (initial true) 2 (asThread (done 2)) prepared [(result 12).toExpr]
private def secondT := replaceAndAppend firstT 1 (asThread (done 1)) prepared [(result 11).toExpr]

private theorem birth_two : Fork.Step table (initial true) 2 [(result 12).toExpr] firstT :=
  fork_selected rfl

private theorem birth_one : Fork.Step table firstT 1 [(result 11).toExpr] secondT :=
  fork_selected rfl

theorem adequate : Adequacy table table Eq (initial true) (initial false) :=
  Example18.OpenCall.Context.Coherent.Pool.Growing.adequacy compatible seed

/-- Slot 2's source store and discard run before its fork. Slot 1 then
replays on the overwritten heap, and the original slot still runs. -/
theorem checked_execution :
    ∃ ready t s,
      Concurrent.PoolSteps (Entry.Scheduled.Step table) (initial false) [2, 2] ready ∧
      ready.threads.length = 3 ∧
      ready.state.heap (1, 0) = some (.integer 7) ∧ ready.state.heap (2, 0) = some (.integer 22) ∧
      Finite.Steps table (initial true) [2, 1, 0] t ∧
      Finite.Steps table (initial false) [2, 2, 2, 1, 1, 1, 0] s ∧
      t.state.heap (1, 0) = some (.integer 7) ∧ t.state.heap (2, 0) = some (.integer 8) ∧
      s.state.heap (1, 0) = some (.integer 21) ∧ s.state.heap (2, 0) = some (.integer 22) ∧
      s.threads[0]? = some (.inr (.val [.integer 0])) ∧
      s.threads[3]? = some (.inr (.val [.integer 12])) ∧
      s.threads[4]? = some (.inr (.val [.integer 11])) ∧
      StateRel Eq view owners t.state s.state ∧
      ∃ born transferred,
        Fork.Step table ready 2 [.val [.integer 12]] born ∧ AssignedWithin transferred born ∧
        LocalByte view transferred 3 2 1 (.integer 22) born.state ∧
        LocalByte view transferred 1 1 0 (.integer 7) born.state := by
  let afterTwo := writeAt 2 prepared
  let readyTwo := (initial false).replace 2 (.inl (forkCode 2)) afterTwo
  let firstS := replaceAndAppend readyTwo 2 (asThread (done 2)) afterTwo [(result 12).toExpr]
  obtain ⟨prefixTwo, restoredTwo⟩ :=
    replay_owned_write (program := table) (tail := forkCode 2) prepared_related prepared_wf owned_two (value 2)
  obtain ⟨_, runTwo, out, birth, paired, _, _, _⟩ :=
    replay_and_append (childRank := 6) compatible seed rfl rfl birth_two prefixTwo
      (effect_iff.mpr restoredTwo.effect)
      (.discard poison poison (Ownership.result_at (result 2) restoredTwo.related restoredTwo.wf))
      (Ownership.result_at (result 12) restoredTwo.related restoredTwo.wf)
  obtain ⟨_, eqTwo⟩ := fork_selected_inv (p := readyTwo) (parent := (result 2).toExpr)
    (child := (result 12).toExpr) rfl birth
  change out = firstS at eqTwo
  subst out
  have bornTwo := birth
  have first := Finite.append (Finite.of_scheduled runTwo) (.cons birth .refl)
  let afterOne := writeAt 1 afterTwo
  let readyOne := firstS.replace 1 (.inl (forkCode 1)) afterOne
  let secondS := replaceAndAppend readyOne 1 (asThread (done 1)) afterOne [(result 11).toExpr]
  have stable : LocalByte view assigned 1 1 0 (.integer 7) afterTwo :=
    effect_foreign_byte restoredTwo.effect (by decide : 1 ≠ 2) owned_one
  obtain ⟨prefixOne, restoredOne⟩ := replay_owned_write (program := table) (tail := forkCode 1)
    restoredTwo.related restoredTwo.wf stable (value 1)
  obtain ⟨_, runOne, out, birth, _, _, _, _⟩ :=
    replay_and_append (childRank := 5) compatible paired rfl rfl birth_one prefixOne
      (effect_iff.mpr restoredOne.effect)
      (.discard poison poison (Ownership.result_at (result 1) restoredOne.related restoredOne.wf))
      (Ownership.result_at (result 11) restoredOne.related restoredOne.wf)
  obtain ⟨_, eqOne⟩ := fork_selected_inv (p := readyOne) (parent := (result 1).toExpr)
    (child := (result 11).toExpr) rfl birth
  change out = secondS at eqOne
  subst out
  have lastT := discard_selected (program := table) (pool := secondT) (i := 0) (result := poison) (tail := (result 0).toExpr) rfl
  have lastS := discard_selected (program := table) (pool := secondS) (i := 0) (result := poison) (tail := (result 0).toExpr) rfl
  refine ⟨readyTwo, _, _, runTwo, rfl, rfl, rfl, .cons birth_two (.cons birth_one (.cons lastT .refl)),
    Finite.append first (Finite.append (Finite.of_scheduled runOne) (.cons birth (.cons lastS .refl))),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, restoredOne.related, ?_⟩
  have inside : AssignedWithin assigned readyTwo := by
    intro b i owner
    match b with
    | 0 | _ + 3 => simp [assigned] at owner
    | 1 | 2 => cases Option.some.inj owner; decide
  let transfer (b : Block) := b == 2
  have ⟨_, _, _, fits⟩ := split_at_fork inside transfer (parent := (result 2).toExpr)
    (child := (result 12).toExpr) rfl bornTwo
  exact ⟨firstS, _, bornTwo, fits,
    split_byte (fresh := 3) (child := transfer) restoredTwo.selected,
    split_sibling (fresh := 3) (child := transfer) (by decide : 1 ≠ 2) stable⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.ReplayClient
