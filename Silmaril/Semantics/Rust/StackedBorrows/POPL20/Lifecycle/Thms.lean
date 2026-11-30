module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Lifecycle

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

/-- The returned predecessor is the least strict upper bound on occupied block predecessors. -/
theorem freshBlock_le_iff (heap : Heap) (bound : Nat) :
    heap.freshBlock.predecessor ≤ bound ↔
      ∀ loc : Location, (heap[loc]?).isSome → loc.block.predecessor < bound :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.freshBlock_le_iff heap bound

theorem freshBlock_lookup (heap : Heap) (offset : Int) :
    heap[Location.mk heap.freshBlock offset]? = none :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.freshBlock_lookup heap offset

theorem freshBlock_stack_lookup {state : State} (wf : state.Wf) (offset : Int) :
    state.memory.stacks[Location.mk state.memory.heap.freshBlock offset]? = none :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.freshBlock_stack_lookup wf offset

theorem initializeAllocation_cells (memory : Memory) (base : Location) (size nextTag : Nat) :
    AllocationCells memory (memory.initializeAllocation base size nextTag) base size nextTag :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.initializeAllocation_cells memory base size nextTag

theorem endCall_eq_some_iff {state after : State} {call : CallId} :
    state.endCall call = some after ↔
      ∃ rest, state.calls = call :: rest ∧ after = { state with calls := rest } :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.endCall_eq_some_iff

/-- The executable transition accepts exactly the event and target state of the paired rules. -/
theorem runLifecycle_eq_some_iff {state after : State} {event : LifecycleEvent} :
    state.runLifecycle event = some after ↔ LifecycleStep state event after :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.runLifecycle_eq_some_iff

theorem State.initial_wf : State.initial.Wf :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.initial_wf

theorem LifecycleStep.preserves_wf {state after : State} {event : LifecycleEvent}
    (step : LifecycleStep state event after) (wf : state.Wf) : after.Wf :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.lifecycleStep_preserves_wf step wf

/-- The call ID just issued cannot be a protector ID already stored in a well-formed state. -/
theorem initCall_isProtected {state : State} {loc : Location} {stack : Stack} {item : Item}
    (wf : state.Wf) (lookup : state.memory.stacks[loc]? = some stack) (mem : item ∈ stack) :
    item.isProtected state.initCall.2.calls = item.isProtected state.calls :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.initCall_isProtected wf lookup mem

/-- Exiting deactivates exactly the matching call ID among live protectors. -/
theorem endCall_isProtected {state after : State} {call : CallId}
    (wf : state.Wf) (step : state.endCall call = some after) (item : Item) :
    item.isProtected after.calls =
      (item.isProtected state.calls && !(decide (item.protector = some call))) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.endCall_isProtected wf step item

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
