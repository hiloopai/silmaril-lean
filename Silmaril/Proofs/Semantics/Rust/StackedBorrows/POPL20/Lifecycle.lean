module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Thms
import all Std.Data.ExtDHashMap.Basic

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Std.ExtHashMap

private theorem freshFold_le_iff (keys : List Location) (bound : Nat) :
    keys.foldr (fun loc n => max (loc.block.predecessor + 1) n) 0 ≤ bound ↔
      ∀ loc ∈ keys, loc.block.predecessor < bound := by
  induction keys with
  | nil => simp
  | cons loc keys ih =>
    simp [Nat.max_le, ih, Nat.succ_le_iff, or_imp, forall_and]

theorem freshBlock_le_iff (heap : Heap) (bound : Nat) :
    heap.freshBlock.predecessor ≤ bound ↔
      ∀ loc : Location, (heap[loc]?).isSome → loc.block.predecessor < bound := by
  cases heap with
  | mk inner =>
    induction inner using Std.ExtDHashMap.inductionOn with
    | mk map =>
      change map.keys.foldr (fun loc n => max (loc.block.predecessor + 1) n) 0 ≤ bound ↔
        ∀ loc, (Std.DHashMap.Const.get? map loc).isSome → loc.block.predecessor < bound
      simp only [freshFold_le_iff, Std.DHashMap.mem_keys, Std.DHashMap.Const.isSome_get?_iff_mem]

theorem freshBlock_lookup (heap : Heap) (offset : Int) :
    heap[Location.mk heap.freshBlock offset]? = none := by
  apply Option.not_isSome_iff_eq_none.mp
  intro present
  have lt := (freshBlock_le_iff heap _).mp (Nat.le_refl _) _ present
  exact Nat.lt_irrefl _ lt

theorem freshBlock_stack_lookup {state : State} (wf : state.Wf) (offset : Int) :
    state.memory.stacks[Location.mk state.memory.heap.freshBlock offset]? = none := by
  apply Option.not_isSome_iff_eq_none.mp
  intro present
  have occupied := (wf.domains _).mpr present
  rw [freshBlock_lookup] at occupied
  exact Bool.noConfusion occupied

theorem initializeAllocation_cells (memory : Memory) (base : Location) (size nextTag : Nat) :
    AllocationCells memory (memory.initializeAllocation base size nextTag) base size nextTag := by
  intro loc
  let stack : Stack := [⟨.unique, .tagged nextTag, none⟩]
  by_cases inside : loc ∈ base.range size
  · simp only [Memory.initializeAllocation, ite_eq_left inside]
    constructor
    · obtain ⟨i, hi, rfl⟩ := mem_range.mp inside
      have index : i < (List.replicate size Scalar.poison).length := by simpa using hi
      rw [writeMem_inside index, List.getElem?_replicate_of_lt hi]
    · change (memory.stacks.insertMany ((base.range size).map fun key => (key, stack)))[loc]? =
        some stack
      apply getElem?_insertMany_list_of_mem (beq_self_eq_true loc)
      · rw [List.pairwise_map]
        exact (range_nodup base size).imp fun different => beq_eq_false_iff_ne.mpr different
      · exact List.mem_map.mpr ⟨loc, inside, rfl⟩
  · simp only [Memory.initializeAllocation, ite_eq_right inside]
    constructor
    · apply writeMem_outside
      simpa using inside
    · apply getElem?_insertMany_list_of_contains_eq_false
      simpa using inside

theorem endCall_eq_some_iff {state after : State} {call : CallId} :
    state.endCall call = some after ↔
      ∃ rest, state.calls = call :: rest ∧ after = { state with calls := rest } := by
  cases active : state.calls with
  | nil => simp [State.endCall, active]
  | cons head rest =>
    by_cases same : call = head
    · subst head
      simp [State.endCall, active, eq_comm (a := after)]
    · simp [State.endCall, active, same, Ne.symm same]

theorem runLifecycle_eq_some_iff {state after : State} {event : LifecycleEvent} :
    state.runLifecycle event = some after ↔ LifecycleStep state event after := by
  constructor
  · intro run
    cases event with
    | alloc base tag ty =>
      by_cases accepted : base = ⟨state.memory.heap.freshBlock, 0⟩ ∧ tag = .tagged state.nextTag
      · obtain ⟨rfl, rfl⟩ := accepted
        simp only [State.runLifecycle, State.allocate, and_self, ↓reduceIte,
          Option.some.injEq] at run
        rw [← run]
        exact .alloc ty _ (initializeAllocation_cells _ _ _ _)
      · simp [State.runLifecycle, State.allocate, accepted] at run
    | initCall call =>
      by_cases accepted : call = state.nextCall
      · subst call
        simp only [State.runLifecycle, State.initCall, ↓reduceIte, Option.some.injEq] at run
        rw [← run]
        exact .initCall
      · simp [State.runLifecycle, State.initCall, accepted] at run
    | endCall call value =>
      obtain ⟨rest, top, rfl⟩ := endCall_eq_some_iff.mp run
      exact .endCall call value rest top
  · intro step
    cases step with
    | alloc ty memory cells =>
      have actual := initializeAllocation_cells state.memory ⟨state.memory.heap.freshBlock, 0⟩
        ty.size state.nextTag
      have same : state.memory.initializeAllocation ⟨state.memory.heap.freshBlock, 0⟩
          ty.size state.nextTag = memory := by
        have heap := ext_getElem? fun loc => (actual loc).1.trans (cells loc).1.symm
        have stacks := ext_getElem? fun loc => (actual loc).2.trans (cells loc).2.symm
        cases memory with
        | mk heap' stacks' =>
          change _ = heap' at heap
          change _ = stacks' at stacks
          rw [← heap, ← stacks]
      simp [State.runLifecycle, State.allocate, same]
    | initCall => simp [State.runLifecycle, State.initCall]
    | endCall _ _ rest top => exact endCall_eq_some_iff.mpr ⟨rest, top, rfl⟩

theorem initial_wf : State.initial.Wf := by
  constructor <;> simp [State.initial]

private theorem bounded_mono {item : Item} {tag tag' : Nat} {call call' : CallId}
    (bounded : item.bounded tag call) (tags : tag ≤ tag') (calls : call ≤ call') :
    item.bounded tag' call' := by
  cases item with
  | mk permission itemTag protector =>
    obtain ⟨tagBound, callBound⟩ := bounded
    constructor
    · cases itemTag with
      | tagged id => exact Nat.lt_of_lt_of_le tagBound tags
      | untagged => trivial
    · cases protector with
      | some id => exact Nat.lt_of_lt_of_le callBound calls
      | none => trivial

theorem lifecycleStep_preserves_wf {state after : State} {event : LifecycleEvent}
    (step : LifecycleStep state event after) (wf : state.Wf) : after.Wf := by
  cases step with
  | alloc ty memory cells =>
    constructor
    · intro loc
      rw [(cells loc).1, (cells loc).2]
      split
      · simp
      · exact wf.domains loc
    · intro loc target id lookup
      rw [(cells loc).1] at lookup
      split at lookup
      · cases lookup
      · exact Nat.lt_trans (wf.heapTags loc target id lookup) (Nat.lt_succ_self _)
    · intro loc stack lookup
      rw [(cells loc).2] at lookup
      split at lookup
      · cases lookup
        simp [Item.bounded, taggedIds]
      · obtain ⟨bounds, unique⟩ := wf.stackItems loc stack lookup
        exact ⟨fun item mem => bounded_mono (bounds item mem) (Nat.le_succ _) (Nat.le_refl _),
          unique⟩
    · intro loc stack lookup
      rw [(cells loc).2] at lookup
      split at lookup
      · cases lookup
        simp
      · exact wf.stackNonempty loc stack lookup
    · exact wf.callsNodup
    · exact wf.callsBounded
  | initCall =>
    refine ⟨wf.domains, wf.heapTags, ?_, wf.stackNonempty, ?_, ?_⟩
    · intro loc stack lookup
      obtain ⟨bounds, unique⟩ := wf.stackItems loc stack lookup
      exact ⟨fun item mem => bounded_mono (bounds item mem) (Nat.le_refl _) (Nat.le_succ _),
        unique⟩
    · exact List.nodup_cons.mpr
        ⟨fun mem => Nat.lt_irrefl _ (wf.callsBounded _ mem), wf.callsNodup⟩
    · intro call mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (wf.callsBounded call mem) (Nat.lt_succ_self _)
  | endCall call _ rest top =>
    refine ⟨wf.domains, wf.heapTags, wf.stackItems, wf.stackNonempty, ?_, ?_⟩
    · exact (List.nodup_cons.mp (top ▸ wf.callsNodup)).2
    · intro id mem
      exact wf.callsBounded id (top.symm ▸ List.mem_cons_of_mem call mem)

theorem initCall_isProtected {state : State} {loc : Location} {stack : Stack} {item : Item}
    (wf : state.Wf) (lookup : state.memory.stacks[loc]? = some stack) (mem : item ∈ stack) :
    item.isProtected state.initCall.2.calls = item.isProtected state.calls := by
  have bounded := (wf.stackItems loc stack lookup).1 item mem
  cases protector : item.protector with
  | none => simp [Item.isProtected, protector]
  | some call =>
    have lt : call < state.nextCall := by simpa [Item.bounded, protector] using bounded.2
    simp [State.initCall, Item.isProtected, protector, Nat.ne_of_lt lt]

theorem endCall_isProtected {state after : State} {call : CallId}
    (wf : state.Wf) (step : state.endCall call = some after) (item : Item) :
    item.isProtected after.calls =
      (item.isProtected state.calls && !(decide (item.protector = some call))) := by
  obtain ⟨rest, top, rfl⟩ := endCall_eq_some_iff.mp step
  have absent := (List.nodup_cons.mp (top ▸ wf.callsNodup)).1
  cases protector : item.protector with
  | none => simp [Item.isProtected, protector]
  | some id =>
    by_cases same : id = call
    · subst id
      simp [Item.isProtected, protector, absent]
    · simp [Item.isProtected, protector, top, same]

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20
