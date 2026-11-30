module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Defs
public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Memory
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Heap

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

open scoped List

/-- Offsets in the same allocation name distinct locations. -/
theorem shift_inj {base : Location} {a b : Int} :
    base.shift a = base.shift b ↔ a = b :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.shift_inj

theorem mem_range {base loc : Location} {size : Nat} :
    loc ∈ base.range size ↔ ∃ i : Nat, i < size ∧ loc = base.shift i :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.mem_range

theorem range_nodup (base : Location) (size : Nat) : (base.range size).Nodup :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.range_nodup base size

theorem inRange_iff {base loc : Location} {size : Nat} :
    base.inRange size loc = true ↔ loc ∈ base.range size :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.inRange_iff

/-- The finite update exists exactly when the action succeeds on each original stack. -/
theorem forEach_succeeds_iff {base n act stacks} :
    (∃ after, forEach base act n stacks = some after) ↔
      ∀ i : Nat, i < n → ∃ stack update,
        stacks[base.shift i]? = some stack ∧ act stack = some update :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.forEach_succeeds_iff

theorem forEach_eq_some_iff {base n act stacks after} :
    forEach base act n stacks = some after ↔
      (∀ i : Nat, i < n → ∃ stack,
        stacks[base.shift i]? = some stack ∧ act stack = some (after[base.shift i]?)) ∧
      (∀ loc, loc ∉ base.range n → after[loc]? = stacks[loc]?) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.forEach_eq_some_iff

/-- Every covered location must have a stack satisfying the POPL20 access premises.
The produced stack is the exact local result. Every other lookup is preserved, in
this block and in all other blocks. -/
theorem memoryAccess_eq_some_iff {stacks base size access tag calls after} :
    memoryAccess stacks base size access tag calls = some after ↔
      (∀ i : Nat, i < size → ∃ stack index result,
        stacks[base.shift i]? = some stack ∧ after[base.shift i]? = some result ∧
        AccessRel stack access tag calls index result) ∧
      (∀ loc, loc ∉ base.range size → after[loc]? = stacks[loc]?) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.memoryAccess_eq_some_iff

/-- Success is equivalent to the existence of per-location access witnesses in the input map. -/
theorem memoryAccess_succeeds_iff {stacks base size access tag calls} :
    (∃ after, memoryAccess stacks base size access tag calls = some after) ↔
      ∀ i : Nat, i < size → ∃ stack index result,
        stacks[base.shift i]? = some stack ∧ AccessRel stack access tag calls index result :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.memoryAccess_succeeds_iff

/-- Successful reads and writes preserve the full ordered list of actively protected
items at every location, with their permissions, tags and multiplicities. -/
theorem memoryAccess_preserves_protected {stacks base size access tag calls after}
    (success : memoryAccess stacks base size access tag calls = some after) (loc : Location) :
    after[loc]?.map (List.filter (Item.isProtected calls)) =
      stacks[loc]?.map (List.filter (Item.isProtected calls)) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.memoryAccess_preserves_protected success loc

/-- Access leaves a nonempty stack and can only take a sublist of the pairs of
tags and protector IDs. A read may change an item's permission. -/
theorem access_stack_metadata {stack access tag calls index result}
    (rel : AccessRel stack access tag calls index result) :
    result ≠ [] ∧
      result.map (fun item => (item.tag, item.protector)) <+
        stack.map (fun item => (item.tag, item.protector)) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.access_stack_metadata rel

/-- The range access preserves nonemptiness and per-stack tagged-ID uniqueness. -/
theorem memoryAccess_stack_invariants {stacks base size access tag calls after} {loc : Location} {result : Stack}
    (success : memoryAccess stacks base size access tag calls = some after)
    (lookup : after[loc]? = some result) :
    ∃ stack, stacks[loc]? = some stack ∧ (stack ≠ [] → result ≠ []) ∧
      taggedIds result <+ taggedIds stack :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.memoryAccess_stack_invariants success lookup

/-- All covered stacks require a write grant and absence of active protectors.
Exactly the covered stacks are deleted. -/
theorem memoryDeallocated_eq_some_iff {stacks base size tag calls after} :
    memoryDeallocated stacks base size tag calls = some after ↔
      (∀ i : Nat, i < size → ∃ stack,
        stacks[base.shift i]? = some stack ∧ after[base.shift i]? = none ∧
          (∃ item ∈ stack, item.matches .write tag = true) ∧
          stack.filter (Item.isProtected calls) = []) ∧
      (∀ loc, loc ∉ base.range size → after[loc]? = stacks[loc]?) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.memoryDeallocated_eq_some_iff

theorem reborrowRange_eq_some_iff {stacks base size parent item calls after} :
    reborrowRange stacks base size parent item calls = some after ↔
      (∀ i : Nat, i < size → ∃ stack result,
        stacks[base.shift i]? = some stack ∧ after[base.shift i]? = some result ∧
          GrantRel stack parent item calls result) ∧
      (∀ loc, loc ∉ base.range size → after[loc]? = stacks[loc]?) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.reborrowRange_eq_some_iff

theorem readMem_eq_some_iff {heap base size value} :
    readMem heap base size = some value ↔
      value.length = size ∧ ∀ i : Nat, i < size → heap[base.shift i]? = value[i]? :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.readMem_eq_some_iff

theorem heapRangeDefined_iff {heap base size} :
    heapRangeDefined heap base size = true ↔
      ∀ i : Nat, i < size → (heap[base.shift i]?).isSome :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.heapRangeDefined_iff

/-- The `DeallocBS` domain premise applies to all signed offsets of the same block. -/
theorem heapBlockExact_iff {heap base size} :
    heapBlockExact heap base size = true ↔
      ∀ loc : Location, loc.block = base.block →
        ((heap[loc]?).isSome ↔ loc ∈ base.range size) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.heapBlockExact_iff

theorem writeMem_inside {heap base value} {i : Nat} (hi : i < value.length) :
    (writeMem heap base value)[base.shift i]? = value[i]? :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.writeMem_inside hi

theorem writeMem_outside {heap base value loc} (outside : loc ∉ base.range value.length) :
    (writeMem heap base value)[loc]? = heap[loc]? :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.writeMem_outside outside

theorem freeMem_lookup {heap base size loc} :
    (freeMem heap base size)[loc]? =
      if loc ∈ base.range size then none else heap[loc]? :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.freeMem_lookup

theorem copyRange_eq_some_iff {memory base size tag calls value after} :
    copyRange memory base size tag calls = some (value, after) ↔
      readMem memory.heap base size = some value ∧
        memoryAccess memory.stacks base size .read tag calls = some after.stacks ∧
        after.heap = memory.heap :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.copyRange_eq_some_iff

theorem writeRange_eq_some_iff {memory base size tag calls value after} :
    writeRange memory base size tag calls value = some after ↔
      value.length = size ∧ heapRangeDefined memory.heap base size = true ∧
        memoryAccess memory.stacks base size .write tag calls = some after.stacks ∧
        after.heap = writeMem memory.heap base value :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.writeRange_eq_some_iff

theorem freeRange_eq_some_iff {memory base size tag calls after} :
    freeRange memory base size tag calls = some after ↔
      heapBlockExact memory.heap base size = true ∧
        memoryDeallocated memory.stacks base size tag calls = some after.stacks ∧
        after.heap = freeMem memory.heap base size :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.freeRange_eq_some_iff

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
