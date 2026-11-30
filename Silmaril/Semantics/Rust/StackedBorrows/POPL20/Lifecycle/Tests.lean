module

import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms
meta import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Defs

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

private def old : Location := ⟨⟨4⟩, -3⟩
private def oldStack : Stack := [⟨.unique, .tagged 0, none⟩]
private def occupied : State :=
  ⟨⟨(∅ : Heap).insert old (.int 42), (∅ : Stacks).insert old oldStack⟩, [0], 1, 1⟩

private def two : PointeeType := .product [.fixedSize 1, .unsafeCell (.fixedSize 1)]
private def allocated := occupied.allocate two
private def base : Location := ⟨⟨5⟩, 0⟩

-- Select above the maximum block even if it is present only at a negative offset.
#guard decide ((allocated.1, allocated.2.1, allocated.2.2.nextTag, allocated.2.2.nextCall) =
  (base, .tagged 1, 2, 1))

#guard decide ((base.range 2).map (fun loc => allocated.2.2.memory.heap[loc]?) =
  [some .poison, some .poison])
#guard decide ((base.range 2).map (fun loc => allocated.2.2.memory.stacks[loc]?) =
  [some [⟨.unique, .tagged 1, none⟩], some [⟨.unique, .tagged 1, none⟩]])
#guard decide (allocated.2.2.memory.heap[old]? = some (.int 42))
#guard decide (allocated.2.2.memory.stacks[old]? = some oldStack)
#guard (allocated.2.2.memory.heap[base.shift 2]?).isNone
#guard (allocated.2.2.memory.stacks[base.shift (-1)]?).isNone
#guard (occupied.runLifecycle (.alloc base (.tagged 1) two)).isSome
#guard (occupied.runLifecycle (.alloc (base.shift 1) (.tagged 1) two)).isNone
#guard (occupied.runLifecycle (.alloc base .untagged two)).isNone

-- A zero-size allocation consumes a tag while leaving the block available.
private def emptyAlloc := State.initial.allocate (.fixedSize 0)
private def nextAlloc := emptyAlloc.2.2.allocate (.fixedSize 1)
#guard decide (emptyAlloc.1 = ⟨⟨0⟩, 0⟩ ∧ nextAlloc.1 = emptyAlloc.1 ∧ nextAlloc.2.1 = .tagged 1)
#guard (emptyAlloc.2.2.memory.stacks[emptyAlloc.1]?).isNone

private def entered := State.initial.initCall.2.initCall
#guard decide (entered.1 = 2 ∧ entered.2.calls = [2, 1, 0] ∧ entered.2.nextCall = 3)
#guard (entered.2.endCall 1).isNone
#guard (State.initial.runLifecycle (.initCall 0)).isNone
#guard decide ((entered.2.runLifecycle (.endCall 2 [.ptr base (.tagged 99)])).map
  (fun state => (state.calls, state.nextTag, state.nextCall)) = some ([1, 0], 0, 3))
#guard decide ((entered.2.endCall 2).map (fun state => state.initCall.1) = some 3)
#guard decide ((State.initial.endCall 0).map State.calls = some [])
#guard ((State.initial.endCall 0).bind (fun state => state.endCall 0)).isNone

-- The existing FnEntry retag and deallocation checks observe the same protector
-- before and after its call exits.
private def protectThenFree : Option (Bool × Bool × Bool) := do
  let (loc, root, state) := State.initial.allocate (.fixedSize 1)
  let (call, active) := state.initCall
  let (_, memory, nextTag) ← retagMemory active.memory active.nextTag active.calls
    loc root .fnEntry (.ref true) (.fixedSize 1)
  let after ← ({ active with memory, nextTag } : State).endCall call
  let item ← (after.memory.stacks[loc]?).bind List.head?
  return (decide (item.protector = some call),
    (freeRange memory loc 1 root active.calls).isSome,
    (freeRange after.memory loc 1 root after.calls).isSome)

#guard protectThenFree == some (true, false, true)

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
