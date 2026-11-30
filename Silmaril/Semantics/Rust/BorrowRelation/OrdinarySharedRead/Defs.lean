module

public import Silmaril.Semantics.Rust.RustBelt.Defs
public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.Thms

/-!
# Canonical ordinary shared-read fragment across three Rust models

Defines the state relation (`Related`), handle-aliasing admission predicate (`HandlesAt`),
value embedding (`wordOfByte`), and POPL20 read-observation adapters (`stackRead`,
`stackReads`) used by `Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Thms`
to compare finite sequences of ordinary shared reads of one initialized byte across the
merged `RustBelt`, `StackedBorrows.POPL20`, and `TreeBorrows` Lean slices.

## Canonical admitted fragment

The trace starts *after* setup at one initialized byte `byte : UInt8`:
- **RustBelt:** a fixed store `belt` and selected `location` with
  `belt.ordinaryWord location = some (wordOfByte byte)`, and any finite handle list
  `handles` whose entries all resolve to `location` (`HandlesAt`, allowing empty lists,
  repeats, and distinct aliasing handles).
- **POPL20 Stacked Borrows:** a top-first `stack` whose head item has tag `.tagged tag`
  and permission `.sharedRO` or `.sharedRW` (`TopShared`), with arbitrary protector,
  tail, and fixed `calls : POPL20.ActiveCalls`. Both permissions grant `.read` at index
  `0` without mutating the stack; including `.sharedRW` reflects POPL20's read-grant
  rule rather than claiming interior mutability for RustBelt's `Slot.ordinary`.
- **Tree Borrows:** the unique state `tree` reached from `TreeBorrows.State.initial byte`
  by `.retag .root .shared`, issuing `treeTag = [1]` in `.frozen` under `.root` in
  `.unique`.

## Observable payload in the POPL20 metadata simulation

`POPL20.access1` checks borrow metadata only (`Option (Nat × Stack)`) and does not store
scalar memory. `stackRead` and `stackReads` pair `access1` with an externally supplied
read-only `byte : UInt8`, returning that byte if and only if the borrow check succeeds
and threading the returned stack across reads.

## Value alignment and scope

`wordOfByte` zero-extends `UInt8` (`0..255`) into RustBelt's 32-bit `Word` (`BitVec 32`),
while Tree Borrows and the POPL20 adapter observe `UInt8` directly. These definitions
relate the standalone Lean slices on a fixed read-only, single-location fragment; they do
not formalize the full POPL 2018, POPL 2020, or PLDI 2025 operational semantics or Miri.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead

/-- The ordinary RustBelt word corresponding to one unsigned byte. -/
def wordOfByte (byte : UInt8) : RustBelt.Word := BitVec.ofNat 32 byte.toNat

/-- The first child issued by a shared retag from the initial Tree Borrows root. -/
def treeTag : TreeBorrows.Tag := [1]

/-- The selected numeric tag is the top item with a shared read-granting permission
(`.sharedRO` or `.sharedRW`). Its protector and the stack tail are arbitrary. -/
def TopShared (stack : StackedBorrows.POPL20.Stack) (tag : Nat) : Prop :=
  ∃ permission protector below,
    (permission = .sharedRO ∨ permission = .sharedRW) ∧
      stack = ⟨permission, .tagged tag, protector⟩ :: below

/-- Starting states for one initialized byte: a fixed ordinary RustBelt slot, a top
shared POPL20 stack grant for the selected tag, and the Tree Borrows state reached by
the canonical first `.shared` retag from the root. -/
structure Related (belt : RustBelt.State) (location : RustBelt.Location)
    (stack : StackedBorrows.POPL20.Stack) (tag : Nat) (byte : UInt8)
    (tree : TreeBorrows.State) : Prop where
  ordinary : belt.ordinaryWord location = some (wordOfByte byte)
  topShared : TopShared stack tag
  treeShared : (TreeBorrows.State.initial byte).step (.retag .root .shared) =
    .ok (tree, .retagged treeTag)

/-- Every handle in the history resolves to the selected ordinary slot. -/
def HandlesAt (belt : RustBelt.State) (location : RustBelt.Location)
    (handles : List RustBelt.Handle) : Prop :=
  ∀ handle ∈ handles, belt.handles[handle]? = some location

/-- Metadata-guarded read adapter for POPL20 Stacked Borrows: `POPL20.access1` checks
borrow permissions without storing memory, so this wrapper returns the externally
supplied read-only `byte` if and only if the borrow check succeeds. -/
def stackRead (byte : UInt8) (calls : StackedBorrows.POPL20.ActiveCalls)
    (tag : Nat) (stack : StackedBorrows.POPL20.Stack) :
    Option (StackedBorrows.POPL20.Stack × UInt8) := do
  let (_, next) ← StackedBorrows.POPL20.access1 stack .read (.tagged tag) calls
  return (next, byte)

/-- Perform `count` metadata-guarded reads through the selected tag, threading the
returned stack while keeping the external read-only byte and active call list fixed. -/
def stackReads (byte : UInt8) (calls : StackedBorrows.POPL20.ActiveCalls) (tag : Nat) :
    StackedBorrows.POPL20.Stack → Nat → Option (StackedBorrows.POPL20.Stack × List UInt8)
  | stack, 0 => some (stack, [])
  | stack, count + 1 => do
    let (next, value) ← stackRead byte calls tag stack
    let (final, values) ← stackReads byte calls tag next count
    return (final, value :: values)

end Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead
