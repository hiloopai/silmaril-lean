module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Defs
public import Std.Data.ExtHashMap

/-!
# POPL 2020 finite borrow-memory ranges

This layer follows the frozen
[POPL20 Coq artifact](https://gitlab.mpi-sws.org/FP/stacked-borrows/tree/1e98a4b8b70684247390b3cfee5c68b1a889ab30).
`theories/lang/lang_base.v` defines locations, scalars and the two finite maps.
`theories/lang/bor_semantics.v` defines `for_each`, `memory_read`, `memory_written`,
`memory_deallocated` and `reborrowN`. `theories/lang/expr_semantics.v` defines the
scalar operations and the heap premises of `CopyBS`, `WriteBS` and `DeallocBS`.

Each offset counts one paper scalar. The heap and the borrow stacks are separate,
as in the source. The combined operations check both maps and return a new state
only on success. The range operations take the type size as a natural number.
The enclosing step rules supply the active call IDs and check the value's pointer
tags against the fresh-tag counter.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

/-- Coq's positive block identifier, represented by its predecessor. -/
structure Block where
  predecessor : Nat
  deriving DecidableEq, Hashable, Repr

structure Location where
  block : Block
  offset : Int
  deriving DecidableEq, Hashable, Repr

def Location.shift (base : Location) (delta : Int) : Location :=
  ⟨base.block, base.offset + delta⟩

/-- Locations in increasing offset order. -/
def Location.range (base : Location) (size : Nat) : List Location :=
  (List.range size).map fun i : Nat => base.shift i

/-- The signed interval within the base allocation. -/
def Location.inRange (base : Location) (size : Nat) (loc : Location) : Bool :=
  decide (loc.block = base.block ∧ base.offset ≤ loc.offset ∧ loc.offset < base.offset + size)

inductive Scalar where
  | poison
  | int (value : Int)
  | ptr (location : Location) (tag : Tag)
  | fnPtr (name : String)
  deriving DecidableEq, Repr

/-- Coq's `stack_item_tagged_NoDup` checks these IDs. Repeated untagged items are permitted. -/
def taggedIds (stack : Stack) : List Nat :=
  (stack.map Item.tag).filterMap fun
    | .tagged id => some id
    | .untagged => none

abbrev Value := List Scalar
abbrev Heap := Std.ExtHashMap Location Scalar
abbrev Stacks := Std.ExtHashMap Location Stack

structure Memory where
  heap : Heap
  stacks : Stacks

/-- Coq `for_each` visits the highest remaining offset first. An absent input stack or a
failed action rejects the whole operation. The inner option selects replacement or deletion. -/
def forEach (base : Location) (act : Stack → Option (Option Stack)) :
    Nat → Stacks → Option Stacks
  | 0, stacks => some stacks
  | n + 1, stacks => do
    let loc := base.shift n
    let stack ← stacks[loc]?
    let update ← act stack
    forEach base act n (stacks.alter loc fun _ => update)

/-- Coq `memory_read` and `memory_written` update only borrow metadata. -/
def memoryAccess (stacks : Stacks) (base : Location) (size : Nat) (access : AccessKind)
    (tag : Tag) (calls : ActiveCalls) : Option Stacks :=
  forEach base (fun stack => (access1 stack access tag calls).map fun (_, after) => some after)
    size stacks

/-- Coq `memory_deallocated`. Deletion requires a write grant and no active protector
anywhere on every covered stack. -/
def memoryDeallocated (stacks : Stacks) (base : Location) (size : Nat)
    (tag : Tag) (calls : ActiveCalls) : Option Stacks :=
  forEach base (fun stack => (dealloc1 stack tag calls).map fun _ => none) size stacks

/-- Coq `reborrowN`, the uniform-permission grant on one contiguous run. -/
def reborrowRange (stacks : Stacks) (base : Location) (size : Nat)
    (parent : Tag) (item : Item) (calls : ActiveCalls) : Option Stacks :=
  forEach base (fun stack => (grant stack parent item calls).map some) size stacks

/-- Coq `read_mem`, with one scalar per offset and failure on a missing cell. -/
def readMem (heap : Heap) (base : Location) (size : Nat) : Option Value :=
  (base.range size).mapM fun loc => heap[loc]?

/-- Coq `write_mem`. The caller checks the destination domain. -/
def writeMem (heap : Heap) (base : Location) (value : Value) : Heap :=
  heap.insertMany ((base.range value.length).zip value)

/-- Coq `free_mem` deletes the interval in the selected block. -/
def freeMem (heap : Heap) (base : Location) (size : Nat) : Heap :=
  heap.filter fun loc _ => !(base.inRange size loc)

def heapRangeDefined (heap : Heap) (base : Location) (size : Nat) : Bool :=
  (base.range size).all fun loc => heap[loc]?.isSome

/-- The scalar heap domain in the base block is exactly the range, as in `DeallocBS`.
Other blocks may have any domain. -/
def heapBlockExact (heap : Heap) (base : Location) (size : Nat) : Bool :=
  heapRangeDefined heap base size &&
    (heap.filter fun loc _ => decide (loc.block = base.block) && !(base.inRange size loc)).isEmpty

/-- The scalar copy and borrow read of the same range. -/
def copyRange (memory : Memory) (base : Location) (size : Nat)
    (tag : Tag) (calls : ActiveCalls) : Option (Value × Memory) := do
  let value ← readMem memory.heap base size
  let stacks ← memoryAccess memory.stacks base size .read tag calls
  return (value, { memory with stacks })

/-- The scalar store and borrow write of the same range. -/
def writeRange (memory : Memory) (base : Location) (size : Nat)
    (tag : Tag) (calls : ActiveCalls) (value : Value) : Option Memory := do
  if value.length != size || !(heapRangeDefined memory.heap base size) then none
  else
    let stacks ← memoryAccess memory.stacks base size .write tag calls
    return ⟨writeMem memory.heap base value, stacks⟩

/-- The scalar exact-block check and borrow deallocation of the same range. -/
def freeRange (memory : Memory) (base : Location) (size : Nat)
    (tag : Tag) (calls : ActiveCalls) : Option Memory := do
  if heapBlockExact memory.heap base size then
    let stacks ← memoryDeallocated memory.stacks base size tag calls
    return ⟨freeMem memory.heap base size, stacks⟩
  else none

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
