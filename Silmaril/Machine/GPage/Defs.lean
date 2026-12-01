module

public import Silmaril.Machine.Page.Defs

/-! # Universe-polymorphic compressed pages (`Silmaril.Machine.GPage`)

`GPage α h` is a height-indexed binary tree representing `2^h` values of type
`α`, generalising `Page h` (≡ `GPage UInt8 h`) from bytes to any type `α`.

## Representation

* `GPage.uniform a` stores every entry of the page as the value `a` with one
  constructor; a zero-like page of any size takes O(1) space.
* `GPage.branch left right` stores the left and right halves separately; valid
  at height `h + 1`, each half a `GPage α h`.

The smart constructor `GPage.mkBranch` requires `BEq α` and collapses two
identical uniform halves into a single uniform (the normalization rule).
Normalization is **sound** when `[LawfulBEq α]` holds; without `LawfulBEq`,
the smart constructor is still well-typed but the normalization property
(`mkBranch (.uniform a) (.uniform a) = .uniform a`) is only asserted, not
proved. All normalization laws therefore carry `[LawfulBEq α]` constraints.

## Read / update

* **`GPage.read p i`** returns the value at Nat index `i` (meaningful when
  `i < 2^h`; out-of-range reads return the uniform leaf value without wrapping
  or error — same behaviour as `Page.read`).
* **`GPage.readFin`** is the public `Fin (2^h)`-indexed form.
* **`GPage.update p i v`** returns a new page with entry `i` set to `v`.
  Copy-on-write: a uniform page is split into two uniform halves before
  updating one side. The returned tree is normalised via `mkBranch`.
* **`GPage.updateFin`** is the public `Fin (2^h)`-indexed update.

## Safe Int wrappers

`GPage.get?` and `GPage.store?` accept `Int` indices:
- Negative indices: always return `none` / leave the page unchanged.
- Indices `≥ 2^h`: always return `none` / leave the page unchanged.
- In-range `[0, 2^h)`: read or update at `i.toNat`.
No silent index wrapping occurs.

## Pure map

`GPage.map f` applies `f : α → β` to every stored value structurally:
* `map f (.uniform a) = .uniform (f a)` — preserves compression.
* `map f (.branch l r) = .branch (map f l) (map f r)` — no normalization.

Map laws: `map id = id`, `map (g ∘ f) = map g ∘ map f`.

## Isomorphism with `Page h`

`GPage.toPage : GPage UInt8 h → Page h` and
`GPage.ofPage : Page h → GPage UInt8 h` are inverse structural isomorphisms:
both round-trips are definitional equalities.
Read coherence: `(toPage p).read i = p.read i` for all `i`.
Update coherence: `toPage (p.update i v) = (toPage p).update i v`.

## Finite arena pattern

`GPage (Option α) h` models a finite arena of `2^h` optional entries.
See `Silmaril.Machine.Arena.Defs` for the arena API.

## Relation to `SparseTree`

`Silmaril.Prelude.SparseTree` (#6716) is a distinct data structure for
**sparse occupancy** with three-state semantics (`Cell.pastEnd`, `Cell.vacant`,
`Cell.occupied v`) and an explicit `extent` invariant. `GPage` generalises the
byte-page compressor to any value type; its `uniform` constructor collapses
**any** uniform value (not just `none`), and there is no past-end concept.
The two structures are complementary: `GPage` / `Arena` for uniformly
addressed finite pages, `SparseTree` / `Layout` for sparse occupancy with a
logical extent.
-/

@[expose] public section

namespace Silmaril.Machine

universe u v

/-- Type variable for GPage element type; auto-added where `α` appears free.
Declared explicitly because `autoImplicit = false` in this project. -/
variable {α : Type u}

open Silmaril.Machine.Page

/-! ## Core type -/

/-- A height-`h` page of values of type `α`.
- `uniform a` compresses all `2^h` entries to the single value `a`.
- `branch left right` splits the page into two halves, each a `GPage α h`;
  the branch is valid at height `h + 1`. -/
inductive GPage (α : Type u) : Nat → Type u where
  /-- All `2^h` entries equal `a`. Valid at any height. -/
  | uniform {h : Nat} (a : α) : GPage α h
  /-- Two halves, each a `GPage α h`; together a `GPage α (h + 1)`. -/
  | branch {h : Nat} (left right : GPage α h) : GPage α (h + 1)

instance {h : Nat} [Inhabited α] : Inhabited (GPage α h) where
  default := .uniform default

/-! ## Smart constructor -/

/-- Build a `GPage α (h + 1)` from two halves. When both halves are uniform
with the same value (`a == b`), collapses to a single `uniform a`.
Requires `BEq α`; the normalization property is sound when `[LawfulBEq α]`
holds (see `Silmaril.Machine.GPage.Thms`). -/
def GPage.mkBranch [BEq α] {h : Nat} (l r : GPage α h) : GPage α (h + 1) :=
  match l, r with
  | .uniform a, .uniform b => if a == b then .uniform a else .branch l r
  | _, _ => .branch l r

/-! ## Read -/

/-- Value at Nat index `i`. Meaningful when `i < 2^h`; out-of-range reads
return the uniform leaf value (the same unspecified-but-total convention as
`Page.read`). -/
def GPage.read : {h : Nat} → GPage α h → Nat → α
  | _, .uniform a, _ => a
  | h + 1, .branch l r, i =>
    if i < 2 ^ h then l.read i else r.read (i - 2 ^ h)

/-- Public `Fin`-indexed read. -/
def GPage.readFin {h : Nat} (p : GPage α h) (i : Fin (2 ^ h)) : α :=
  p.read i.val

/-! ## Update (copy-on-write) -/

/-- Set entry `i` to `v`. Copies only the path from root to the updated leaf,
splitting uniform nodes lazily. Returns a normalised page via `mkBranch`.
Requires `BEq α`; normalization is sound when `[LawfulBEq α]` holds. -/
def GPage.update [BEq α] : {h : Nat} → GPage α h → Nat → α → GPage α h
  | 0, _, _, v => .uniform v
  | h + 1, .uniform a, i, v =>
    if i < 2 ^ h
      then GPage.mkBranch ((.uniform a : GPage α h).update i v) (.uniform a)
      else GPage.mkBranch (.uniform a) ((.uniform a : GPage α h).update (i - 2 ^ h) v)
  | h + 1, .branch l r, i, v =>
    if i < 2 ^ h
      then GPage.mkBranch (l.update i v) r
      else GPage.mkBranch l (r.update (i - 2 ^ h) v)

/-- Public `Fin`-indexed update. -/
def GPage.updateFin [BEq α] {h : Nat} (p : GPage α h) (i : Fin (2 ^ h)) (v : α) : GPage α h :=
  p.update i.val v

/-! ## Safe Int-indexed wrappers -/

/-- Safe get with `Int` index.
- Returns `none` for negative indices (`i < 0`).
- Returns `none` for overflow indices (`i ≥ 2^h`).
- Returns `some (read p i.toNat)` for in-range indices `0 ≤ i < 2^h`.
Never wraps: out-of-range is always `none`. -/
def GPage.get? {h : Nat} (p : GPage α h) (i : Int) : Option α :=
  if 0 ≤ i ∧ i.toNat < 2 ^ h then
    some (p.read i.toNat)
  else
    none

/-- Safe store with `Int` index.
- Returns `none` for negative indices (`i < 0`).
- Returns `none` for overflow indices (`i ≥ 2^h`).
- Returns `some (update p i.toNat v)` for in-range indices `0 ≤ i < 2^h`.
Never wraps: out-of-range is always `none`. -/
def GPage.store? [BEq α] {h : Nat} (p : GPage α h) (i : Int) (v : α) :
    Option (GPage α h) :=
  if 0 ≤ i ∧ i.toNat < 2 ^ h then
    some (p.update i.toNat v)
  else
    none

/-! ## Pure map -/

/-- Apply `f : α → β` to every stored value. Structural:
- `map f (.uniform a) = .uniform (f a)` — preserves compression.
- `map f (.branch l r) = .branch (map f l) (map f r)` — no normalization.
Map laws: `map id = id` and `map (g ∘ f) = map g ∘ map f`
(see `Silmaril.Machine.GPage.Thms`). -/
def GPage.map {β : Type v} (f : α → β) : {h : Nat} → GPage α h → GPage β h
  | _, .uniform a => .uniform (f a)
  | _, .branch l r => .branch (l.map f) (r.map f)

/-! ## Structural utilities -/

/-- Structural node count. A `uniform` page costs 1; a `branch` costs
1 + left + right. For a fully uniform page, `nodeCount = 1`. A sparse update
at height `h` creates at most `2*h + 1` nodes (same bound as `Page`). -/
def GPage.nodeCount : {h : Nat} → GPage α h → Nat
  | _, .uniform _ => 1
  | _, .branch l r => 1 + l.nodeCount + r.nodeCount

/-! ## Isomorphism with `Page h` (byte specialization)

`GPage UInt8 h` is structurally isomorphic to `Page h`. Both round-trips
are definitional equalities, so the isomorphism is witnessed by kernel `rfl`. -/

/-- Structural embedding `GPage UInt8 h → Page h`.
Inverse of `ofPage` (round-trip: `ofPage (toPage p) = p` by `rfl`). -/
def GPage.toPage : {h : Nat} → GPage UInt8 h → Page h
  | _, .uniform b  => .uniform b
  | _, .branch l r => .branch (toPage l) (toPage r)

/-- Structural embedding `Page h → GPage UInt8 h`.
Inverse of `toPage` (round-trip: `toPage (ofPage q) = q` by `rfl`). -/
def GPage.ofPage : {h : Nat} → Page h → GPage UInt8 h
  | _, .uniform b  => .uniform b
  | _, .branch l r => .branch (ofPage l) (ofPage r)

end Silmaril.Machine
