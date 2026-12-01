module

public import Silmaril.Machine.GPage.Defs

/-! # Bounded integer-indexed arenas (`Silmaril.Machine.Arena`)

An **arena** of type `α` at height `h` is a finite map from `Fin (2^h)` to
optional values of type `α`, represented as a `GPage (Option α) h`.

Using `Option α` as the value type separates **absent** slots (value `none`)
from slots that hold a distinguished default; `GPage.uniform none` is the
empty arena in O(1) space.

## API

| Operation | Signature | Semantics |
|-----------|-----------|-----------|
| `empty`   | `Arena α h` | All slots absent (`none`). |
| `lookup`  | `Arena α h → Fin (2^h) → Option α` | Value at the given slot. |
| `store`   | `Arena α h → Fin (2^h) → α → Arena α h` | Write a value. |
| `delete`  | `Arena α h → Fin (2^h) → Arena α h` | Remove a slot. |
| `lookupInt` | `Arena α h → Int → Option (Option α)` | Safe Int-indexed lookup. |

## Two-state semantics: distinction from `SparseTree`

`Arena α h` has **two** logical states per slot: present (`some v`) or absent
(`none`). This is different from `Silmaril.Prelude.SparseTree` (#6716) which
provides a **three**-state occupancy model:

| `SparseTree` | `Arena` | Meaning |
|-------------|---------|---------|
| `Cell.pastEnd` | (not present) | `SparseTree.Layout` has an explicit `extent` invariant; positions ≥ extent are "past the logical end" of the allocation. `Arena` has no extent: all `2^h` positions are always valid. |
| `Cell.vacant` | `none` | Within-extent but unoccupied (`SparseTree`); slot is absent (`Arena`). |
| `Cell.occupied v` | `some v` | Present with value `v`. |

`Arena.lookupInt` returns `Option (Option α)` where the **outer** `none` is
a pure integer-argument guard (`i < 0` or `i ≥ 2^h`) — it is NOT `pastEnd`
semantics. All `2^h` integer addresses are equally valid; there is no
"logical extent" narrower than the tree.

**Use `Silmaril.Prelude.SparseTree`** when you need:
- Explicit past-end / vacant / occupied three-state lookup (`Cell α`).
- A `Layout` with a named extent strictly smaller than `2^h`.
- Dynamic resizing of the occupied prefix.

**Use `Arena α h`** when you need:
- Uniformly addressed finite slots with uniform-value compression.
- Simple present/absent (two-state) semantics at every slot.
- Safe `Int`-indexed access as a bounds-checked view over a fixed-size page.

## Structural note

`Arena α h` normalises: `store a i v` followed by `delete a i` may differ
structurally from the original but agrees semantically (see `Arena.Thms`).

## Examples

Three concrete instantiations are shown at the end of this file:

1. **Nested pages** (`α = Page 4`): a page of `Page4K` pages.
2. **Permission page** (`α = Bool`): a page of boolean permission flags.
3. **Metadata arena** (`α = Nat`): a sparse map from `Fin (2^h)` to natural
   numbers (e.g. object IDs or version counters).

All examples use abstract indices only. No Linux mapping / address semantics.
-/

@[expose] public section

universe u

namespace Silmaril.Machine.Arena

open Silmaril.Machine.GPage
open Silmaril.Machine.Page

/-! ## Core type -/

/-- A finite arena of `2^h` optional slots of type `α`.
Represented as a `GPage (Option α) h`; absent slots are `none`.
`uniform none` is the O(1)-space empty arena. -/
abbrev Arena (α : Type u) (h : Nat) : Type u := GPage (Option α) h

/-! ## Primitive operations -/

/-- The empty arena: all slots absent. O(1) space (`uniform none`). -/
def Arena.empty {α : Type u} {h : Nat} : Arena α h := GPage.uniform none

/-- Lookup the value at slot `i`. Returns `none` for absent slots. -/
def Arena.lookup {α : Type u} {h : Nat} (a : Arena α h) (i : Fin (2 ^ h)) : Option α :=
  a.readFin i

/-- Store value `v` at slot `i`.
Requires `[BEq α]` so that `BEq (Option α)` can be synthesized for the
underlying `GPage.update` (which uses `mkBranch` for normalization).
Normalization is sound when `[LawfulBEq α]` holds. -/
def Arena.store {α : Type u} [BEq α] {h : Nat}
    (a : Arena α h) (i : Fin (2 ^ h)) (v : α) : Arena α h :=
  a.updateFin i (some v)

/-- Delete (clear) slot `i`. Requires `[BEq α]` for the same reason as `store`. -/
def Arena.delete {α : Type u} [BEq α] {h : Nat}
    (a : Arena α h) (i : Fin (2 ^ h)) : Arena α h :=
  a.updateFin i none

/-- Safe Int-indexed lookup.
Returns `none` (outer `none`) when `i < 0` or `i ≥ 2^h`.
Returns `some (lookup a ⟨i.toNat, _⟩)` for in-range `i`. -/
def Arena.lookupInt {α : Type u} {h : Nat} (a : Arena α h) (i : Int) :
    Option (Option α) :=
  a.get? i

/-! ## Structural measure -/

/-- Node count of the underlying tree. `empty` has count 1; each `store` or
`delete` increases the count by at most `2*h` nodes (path copy). -/
def Arena.nodeCount {α : Type u} {h : Nat} (a : Arena α h) : Nat :=
  a.nodeCount

/-! ## Concrete examples

Three abstract arena instantiations. All examples compile; `decide +kernel`
examples are checked in the Lean kernel without native evaluation.
-/

section Examples

/-! ### 1. Nested pages: a page of `Page4K` pages

`PageOfPages h` is a GPage whose slots are themselves `Page4K` values.
This models a "page directory" where each slot holds a 4 KiB page of bytes.
-/

/-- A height-`h` page of `Page4K` values. -/
abbrev PageOfPages (h : Nat) : Type := GPage Page4K h

/-- The empty page-of-pages: every slot holds the zero `Page4K`. -/
def zeroPageOfPages {h : Nat} : PageOfPages h := GPage.uniform Page.zero

/-- Reading any slot of `zeroPageOfPages` returns the zero page. -/
example : (zeroPageOfPages : PageOfPages 2).readFin ⟨0, by norm_num⟩ = Page.zero := rfl

/-- `zeroPageOfPages` is a single `uniform` node. -/
example : (zeroPageOfPages : PageOfPages 4).nodeCount = 1 := rfl

/-! ### 2. Permission page: a page of boolean flags

`PermPage h` stores one `Bool` per slot, representing a permission flag
(e.g. readable/writable). `uniform true` means all slots are permitted;
`uniform false` means all slots are denied.
-/

/-- A height-`h` page of boolean permission flags. -/
abbrev PermPage (h : Nat) : Type := GPage Bool h

/-- A "grant all" permission page: every slot is `true`. -/
def allGranted {h : Nat} : PermPage h := GPage.uniform true

/-- A "deny all" permission page: every slot is `false`. -/
def allDenied {h : Nat} : PermPage h := GPage.uniform false

/-- `allGranted` is uniform (1 node). -/
example : (allGranted : PermPage 8).nodeCount = 1 := rfl

/-- Mapping `not` over `allGranted` gives `allDenied`. -/
example : GPage.map (fun b => !b) (allGranted : PermPage 4) = allDenied := rfl

/-- `allGranted` reads `true` at every slot. -/
example : (allGranted : PermPage 4).readFin ⟨7, by norm_num⟩ = true := rfl

/-! ### 3. Metadata arena: sparse map to `Nat`

`MetaArena h` is a finite arena of optional natural numbers representing
metadata (e.g. object IDs or version counters). The empty arena uses O(1) space.
-/

/-- A height-`h` arena of optional natural numbers. -/
abbrev MetaArena (h : Nat) : Type := Arena Nat h

/-- The empty metadata arena: no entries. -/
def emptyMeta {h : Nat} : MetaArena h := Arena.empty

/-- `emptyMeta` is a single `uniform none` node. -/
example : (emptyMeta : MetaArena 4).nodeCount = 1 := rfl

/-- `emptyMeta` looks up `none` at every slot. -/
example : (emptyMeta : MetaArena 4).lookup ⟨3, by norm_num⟩ = none := rfl

/-- After `store`, the written slot is present. -/
example : ((emptyMeta : MetaArena 4).store ⟨3, by norm_num⟩ 42).lookup ⟨3, by norm_num⟩
    = some 42 := by decide +kernel

/-- Other slots remain absent after `store`. -/
example : ((emptyMeta : MetaArena 4).store ⟨3, by norm_num⟩ 42).lookup ⟨2, by norm_num⟩
    = none := by decide +kernel

/-- Negative Int index returns `none` (outer). -/
example : (emptyMeta : MetaArena 4).lookupInt (-1) = none := by decide +kernel

/-- Overflow Int index returns `none` (outer). -/
example : (emptyMeta : MetaArena 4).lookupInt 16 = none := by decide +kernel

/-- In-range Int index returns the slot value wrapped in `some`. -/
example : (emptyMeta : MetaArena 4).lookupInt 5 = some none := by decide +kernel

/-! ### 4. Sparse write on a tall generic page (height 8, 256 slots)

This example starts from a non-empty page — a `PermPage 8` already updated at
one slot — then performs a second sparse write and checks both reads. It shows
that path-copy update on a taller page correctly threads existing branches:
the first write creates `2*8 + 1 = 17` nodes (path depth 8 from root), and the
second adds another path without touching the first.

We use a height-8 page (256 `Bool` slots) to exercise the full path depth. The
`decide +kernel` tactic has the kernel evaluate the closed term.
-/

/-- A `PermPage 8` with index 10 set to `false` in an otherwise all-`true` page. -/
def sparsePermPage : PermPage 8 := (allGranted : PermPage 8).update 10 false

/-- Index 10 reads `false` after the sparse write. -/
example : (sparsePermPage).readFin ⟨10, by norm_num⟩ = false := by decide +kernel

/-- Index 11 is unaffected and still reads `true`. -/
example : (sparsePermPage).readFin ⟨11, by norm_num⟩ = true := by decide +kernel

/-- Second sparse write: set index 200 to `false`. Both writes are now present. -/
def sparsePermPage2 : PermPage 8 := sparsePermPage.update 200 false

/-- Index 10 still reads `false` after the second write. -/
example : (sparsePermPage2).readFin ⟨10, by norm_num⟩ = false := by decide +kernel

/-- Index 200 reads `false` after the second write. -/
example : (sparsePermPage2).readFin ⟨200, by norm_num⟩ = false := by decide +kernel

/-- Index 100 (untouched) still reads `true`. -/
example : (sparsePermPage2).readFin ⟨100, by norm_num⟩ = true := by decide +kernel

end Examples

end Silmaril.Machine.Arena
