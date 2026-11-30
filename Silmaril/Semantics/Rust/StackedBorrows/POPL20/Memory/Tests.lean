module

import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Thms
meta import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Defs

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

private def base : Location := ⟨⟨0⟩, -1⟩
private def next : Location := ⟨⟨0⟩, 0⟩
private def outside : Location := ⟨⟨0⟩, -2⟩
private def other : Location := ⟨⟨1⟩, -1⟩
private def absent : Location := ⟨⟨2⟩, -1⟩

private def root : Item := ⟨.unique, .tagged 0, none⟩
private def raw : Item := ⟨.sharedRW, .untagged, none⟩
private def unique : Item := ⟨.unique, .tagged 1, none⟩
private def protectedRW : Item := ⟨.sharedRW, .tagged 2, some 7⟩
private def protectedDisabled : Item := ⟨.disabled, .tagged 3, some 7⟩

private def memory : Memory where
  heap := (∅ : Heap).insertMany
    [(base, .poison), (next, .ptr other (.tagged 9)), (other, .int (-42))]
  stacks := (∅ : Stacks).insertMany
    [(base, [unique, raw, root]), (next, [protectedRW, raw, root]), (other, [root])]

private def withOutside : Memory where
  heap := memory.heap.insert outside (.fnPtr "f")
  stacks := memory.stacks.insert outside [protectedDisabled, root]

-- Copy reads in ascending order, treats poison as a scalar, and preserves the pointer tag.
-- Its read disables only the Unique item on the first covered stack.
#guard decide ((copyRange withOutside base 2 .untagged [7]).map
    (fun (value, after) => (value, after.heap[base]?, after.stacks[base]?)) =
    some ([.poison, .ptr other (.tagged 9)], some .poison,
      some [{ unique with permission := .disabled }, raw, root]))
#guard decide ((copyRange withOutside base 2 .untagged [7]).map
    (fun (_, after) => (after.stacks[next]?, after.stacks[outside]?, after.stacks[other]?)) =
    some (some [protectedRW, raw, root], some [protectedDisabled, root], some [root]))

-- Writes cut the incompatible prefix at each location and keep an adjacent protected SharedRW.
private def written : Option Memory :=
  writeRange withOutside base 2 .untagged [7] [.fnPtr "g", .ptr base .untagged]

#guard decide (written.map (fun after => (after.stacks[base]?, after.stacks[next]?)) =
    some (some [raw, root], some [protectedRW, raw, root]))
#guard decide (written.map (fun after => (after.heap[base]?, after.heap[next]?)) =
    some (some (.fnPtr "g"), some (.ptr base .untagged)))
#guard decide (written.map (fun after => (after.heap[outside]?, after.heap[other]?)) =
    some (some (.fnPtr "f"), some (.int (-42))))

-- The higher offset could be updated on its own. The lower protected Disabled item
-- blocks write removal, so the range operation returns no state.
private def blocked : Memory where
  heap := memory.heap
  stacks := (memory.stacks.insert base [protectedDisabled, raw, root]).insert next [unique, raw, root]

#guard decide ((memoryAccess blocked.stacks next 1 .write .untagged [7]).map
    (fun updated => updated[next]?) = some (some [raw, root]))
#guard (writeRange blocked base 2 .untagged [7] [.poison, .poison]).isNone
#guard (copyRange blocked base 2 .untagged [7]).isSome

-- A missing stack and a missing scalar are distinct reasons to reject an access.
#guard (memoryAccess (memory.stacks.erase base) base 2 .read .untagged []).isNone
#guard (copyRange { memory with heap := memory.heap.erase next } base 2 .untagged []).isNone
#guard (writeRange { memory with heap := memory.heap.erase next } base 2 .untagged []
    [.poison, .poison]).isNone
#guard (writeRange memory base 2 .untagged [] [.poison]).isNone

-- Read accepts a SharedRO grant through a tagged reference. The same tag cannot write.
private def shared : Item := ⟨.sharedRO, .tagged 0, none⟩

#guard (memoryAccess (memory.stacks.insert base [shared]) base 2 .read
    (.tagged 0) []).isSome
#guard (memoryAccess (memory.stacks.insert base [shared]) base 2 .write
    (.tagged 0) []).isNone

-- DeallocBS checks the entire scalar block, including a negative offset before the base.
-- The borrow half in isolation only checks and deletes the supplied range.
#guard (memoryDeallocated withOutside.stacks base 2 .untagged []).isSome
#guard (freeRange withOutside base 2 .untagged []).isNone

-- Deallocation rejects an active protector even when ordinary write would keep the item.
#guard (freeRange memory base 2 .untagged [7]).isNone
#guard (freeRange { memory with heap := memory.heap.erase next } base 2 .untagged []).isNone

private def freed : Option Memory := freeRange memory base 2 .untagged []

#guard decide (freed.map (fun after => (after.heap[base]?, after.heap[next]?, after.heap[other]?)) =
    some (none, none, some (.int (-42))))
#guard decide (freed.map (fun after =>
    (after.stacks[base]?, after.stacks[next]?, after.stacks[other]?)) =
    some (none, none, some [root]))

-- Zero-width access and reborrow have no location preconditions. Empty Free needs
-- an empty block, which need not have been allocated.
example (stacks : Stacks) : memoryAccess stacks absent 0 .read (.tagged 99) [] = some stacks :=
  rfl

#guard decide ((copyRange memory absent 0 (.tagged 99) []).map Prod.fst = some [])
#guard (writeRange memory absent 0 (.tagged 99) [] []).isSome
#guard (freeRange memory base 0 (.tagged 99) []).isNone
#guard decide ((freeRange memory absent 0 (.tagged 99) []).map (fun after =>
    (after.heap[base]?, after.stacks[next]?)) = some (some .poison, some [protectedRW, raw, root]))

-- reborrowN inserts into the original stack at the write cut for SharedRW.
-- An equal neighbor deduplicates at the first offset. A separated Untagged item
-- is allowed at the second offset, and tagged-ID uniqueness remains independent.
#guard decide ((reborrowRange memory.stacks base 2 .untagged raw []).map (fun after =>
    (after[base]?, after[next]?)) =
    some (some [unique, raw, root], some [raw, protectedRW, raw, root]))
#guard (reborrowRange memory.stacks absent 0 (.tagged 99) raw []).isSome

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
