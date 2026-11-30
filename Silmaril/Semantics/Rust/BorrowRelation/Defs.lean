module

public import Silmaril.Semantics.Rust.StackedBorrows.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.Thms

/-!
# Nested mutable reborrow trace domain and alignment

Defines the shared single-location event language (`Event`) and translations used by
`Silmaril.Semantics.Rust.BorrowRelation.Thms` to relate the merged one-location
`StackedBorrows` and `TreeBorrows` Lean slices.

## Explicit newest-tag trace domain

`Event` has only `.retag` and `.write (value : UInt8)` with no tag operand: every event
operates on the newest live tag (or the root tag before the first retag). This restriction is
structural, not a dynamic filter, and is load-bearing—allowing arbitrary previously issued
tags admits separating traces (see `sibling_retag_separates` in `Thms.lean`).

## Input, tag, state, and output alignment

- **Initial state:** one allocated, initialized byte `initial : UInt8`, embedded as
  `Int.ofNat initial.toNat` in `StackedBorrows.State.initial` (root tag `0`, stack `[0]`,
  `nextTag = 1`) and stored directly in `TreeBorrows.State.initial` (root path `[]` in
  `.unique`, fresh counter `1`).
- **Action and tag translation:** `stackedActions` threads the current numeric tag (`0`,
  advancing to `tag + 1` on each `.retag`) and emits unprotected mutable retags and
  whole-location `Int` writes. `treeActions` threads the current root-to-leaf path (`[]`,
  advancing to `tag ++ [fresh]` with `fresh + 1` on each `.retag`) and emits unprotected
  `.mutable` retags and whole-location `UInt8` writes.
- **Observation projection:** `projectObservation` maps `.written ↦ some .wrote`,
  `.retagged path ↦ path.getLast?.map .retagged` (extracting the freshly issued number at the
  end of a non-empty path), and `.read _ ↦ none` (explicit reads are outside the current
  `StackedBorrows` slice).

## Scope

These definitions relate the merged standalone Lean slices, not the full POPL 2020 / PLDI 2025
paper operational semantics or Miri.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.BorrowRelation

/-- Each event uses the newest tag, or the root before the first retag. Both models
execute unprotected mutable retags and whole-location writes. -/
inductive Event where
  | retag
  | write (value : UInt8)
  deriving DecidableEq, Repr

/-- Stacked Borrows starts at tag `0`; each retag makes the next number current. -/
def stackedActions (tag : StackedBorrows.Tag) : List Event → List StackedBorrows.Action
  | [] => []
  | .retag :: rest => .retag tag :: stackedActions (tag + 1) rest
  | .write value :: rest => .write tag (Int.ofNat value.toNat) :: stackedActions tag rest

/-- Tree Borrows starts at the empty path. Append the fresh number on each retag. -/
def treeActions (tag : TreeBorrows.Tag) (fresh : Nat) : List Event → List TreeBorrows.Action
  | [] => []
  | .retag :: rest => .retag tag .mutable :: treeActions (tag ++ [fresh]) (fresh + 1) rest
  | .write value :: rest => .write tag value :: treeActions tag fresh rest

/-- Align write acknowledgements and retag identifiers. The issued number is the last
component of a fresh Tree Borrows path. A read has no Stacked Borrows counterpart
in this fragment. -/
def projectObservation : TreeBorrows.Observation → Option StackedBorrows.Observation
  | .written => some .wrote
  | .retagged tag => tag.getLast?.map .retagged
  | .read _ => none

end Silmaril.Semantics.Rust.BorrowRelation
