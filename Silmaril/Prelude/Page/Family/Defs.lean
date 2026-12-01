module

public import Silmaril.Prelude.Page.Defs

/-! # Fixed-height page-family byte-ropes

A **page family** `P : Nat → Type u` pairs every height `h` with a
`PageLike (P h) (2^h)` instance: `P h` is a 2^h-byte page.

## `FamilyTree P h`

An inductively defined byte-rope tree carrying exactly `2^h` bytes:

- `leaf p` stores a single page `p : P h`, contributing `2^h` bytes.
- `node l r` pairs two sub-trees of the same height `h`, forming a tree of
  height `h + 1` with `2^(h+1) = 2 · 2^h` bytes.

Leaves may appear at any height; a `FamilyTree P (h+1)` may hold a leaf on
one branch and a node (with height-`h` sub-trees) on the other, so **mixed
leaf heights** arise naturally with no out-of-bounds ambiguity.

## Bounded byte access and canonical denotation

`FamilyTree.get t i : UInt8` reads byte `i : Fin (2^h)` without materialising
any list. `FamilyTree.toBytes t : List UInt8` is the canonical sized-byte
denotation; its length is always `2^h`. The two agree at every position:
see `FamilyTree.get_eq_toBytes` in the `Thms` header.

Distinguish bounded read (`get`) from explicit flat materialisation
(`toBytes`): consumers that need direct access should use `get`.

## `PageSeq P h c`

A flat, count-indexed collection of `c` same-height-`h` pages, representing
exactly `c * 2^h` bytes. `PageSeq.get` indexes via quotient (`⌊i / 2^h⌋`)
and remainder (`i mod 2^h`); `PageSeq.toBytes` is the joined flat list.

## Module seam note — bridge to #6720

`PageSeq` and `FamilyTree` expose the byte-access and flatten contracts.
Tie to `KBytes.frame` / `PageColl` from `codex/kbytes-page-framing` (#6720)
after the `PageLike` naming in that branch (`page_get`/`page_set`) is
reconciled with the naming here (`get`/`set`). Do not duplicate the framing
implementation here; the bridge is owned by that task.
-/

@[expose] public section

namespace Silmaril

universe u

/-! ## Page family -/

/-- A **page family** `P : Nat → Type u`:  for every height `h` the type
`P h` has a `PageLike (P h) (2^h)` instance, so `P h` represents exactly
`2^h` bytes.

The class is in `Type (u + 1)` because it carries a family of `PageLike`
instances, which are themselves in `Type`.  Use `pageFamily_inst` or the
automatically derived instance `pageFamily_inst P h` to retrieve the
`PageLike` instance for a specific height. -/
class PageFamily (P : Nat → Type u) : Type (u + 1) where
  inst : ∀ h, PageLike (P h) (2^h)

/-- Retrieve the `PageLike (P h) (2^h)` instance from a `PageFamily P`. -/
instance pageFamily_inst (P : Nat → Type u) [fam : PageFamily P] (h : Nat) :
    PageLike (P h) (2^h) :=
  fam.inst h

/-! ## Family tree -/

/-- A fixed-height page-family byte-rope tree.

`FamilyTree P h` is a byte-rope carrying exactly `2^h` bytes:
- `leaf p` holds a single page `p : P h`, contributing `2^h` bytes.
- `node l r` pairs two sub-trees of height `h`, forming a tree of height
  `h + 1` with `2^(h+1) = 2^h + 2^h` bytes.

The type does not carry a `PageFamily P` constraint; that is only required
for the byte-access and denotation operations below. -/
inductive FamilyTree (P : Nat → Type u) : Nat → Type u where
  /-- A leaf: a single page at height `h`. -/
  | leaf {h : Nat} (p : P h) : FamilyTree P h
  /-- A node: two sub-trees of the same height `h`, yielding height `h+1`. -/
  | node {h : Nat} (l r : FamilyTree P h) : FamilyTree P (h + 1)

namespace FamilyTree

variable {P : Nat → Type u}

/-! ### Bounded byte access -/

/-- Read byte `i` of tree `t` directly, without materialising any list.

For a `leaf p`, reads `PageLike.get p i`.
For a `node l r`, routes to the left sub-tree if `i.val < 2^h`, otherwise
to the right sub-tree at byte offset `i.val - 2^h`. -/
def get [PageFamily P] : {h : Nat} → FamilyTree P h → Fin (2^h) → UInt8
  | _, leaf p, i => PageLike.get p i
  | h+1, node l r, i =>
    if hlt : i.val < 2^h then
      get l ⟨i.val, hlt⟩
    else
      have hge : 2^h ≤ i.val := Nat.le_of_not_lt hlt
      have hpow : 2^(h+1) = 2^h + 2^h := by rw [Nat.pow_succ]; omega
      have hi2 : i.val < 2^h + 2^h := by omega
      get r ⟨i.val - 2^h, by omega⟩

/-! ### Canonical sized-byte denotation -/

/-- `toBytes t` is the canonical flat list denotation of tree `t`.

- For a `leaf p`: `PageLike.toList p` (length `2^h`).
- For a `node l r`: `toBytes l ++ toBytes r` (length `2^(h+1)`).

This is the **sized-byte denotation**: it always produces exactly `2^h` bytes.
Prefer `get` for direct byte access; use `toBytes` for interoperability with
`BytesLike` interfaces and flatness proofs. -/
def toBytes [PageFamily P] : {h : Nat} → FamilyTree P h → List UInt8
  | _, leaf p => PageLike.toList p
  | _, node l r => toBytes l ++ toBytes r

/-! ### Observational equivalence -/

/-- Two trees are **observationally equivalent** when they produce the same
byte at every position.

This is the right notion of equality for tree-based reasoning: it is
insensitive to internal tree structure (how leaves are split into nodes) and
coincides with `toBytes` equality (see `equiv_iff_toBytes_eq` in `Thms`). -/
def Equiv [PageFamily P] {h : Nat} (t₁ t₂ : FamilyTree P h) : Prop :=
  ∀ i : Fin (2^h), get t₁ i = get t₂ i

end FamilyTree

/-! ## Count-indexed same-height collection -/

/-- A flat, count-indexed collection of `c` pages, all at height `h`.

Represents `c * 2^h` bytes in page order. Indexing uses quotient and
remainder: byte `i : Fin (c * 2^h)` lives in page `⌊i / 2^h⌋` at byte
offset `i mod 2^h`.

The collection is ordered: `PageSeq.toBytes` concatenates pages in index
order, page `0` first. -/
structure PageSeq (P : Nat → Type u) [PageFamily P] (h : Nat) (c : Nat) where
  /-- The pages, indexed by `Fin c`. -/
  pages : Fin c → P h

namespace PageSeq

variable {P : Nat → Type u} [PageFamily P] {h c : Nat}

/-! ### Bounded byte access -/

/-- Read byte `i` of a page sequence via quotient-and-remainder indexing.

Byte `i` lives in page `⌊i.val / 2^h⌋` at position `i.val mod 2^h`. -/
def get (s : PageSeq P h c) (i : Fin (c * 2^h)) : UInt8 :=
  have hq : i.val / 2^h < c :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).mpr i.isLt
  have hr : i.val % 2^h < 2^h :=
    Nat.mod_lt _ (Nat.two_pow_pos h)
  PageLike.get (s.pages ⟨i.val / 2^h, hq⟩) ⟨i.val % 2^h, hr⟩

/-! ### Canonical byte denotation -/

/-- `toBytes s` is the flat list of all bytes in page order.

Defined as the flat (`List.flatten`) join of the per-page `PageLike.toList`
lists in index order. Its length is `c * 2^h` (see `length_toBytes` in `Thms`).

Prefer `get` for direct byte access; use `toBytes` to relate to byte-string
interfaces and to state framing laws. -/
def toBytes (s : PageSeq P h c) : List UInt8 :=
  List.flatten (List.ofFn (fun i => PageLike.toList (s.pages i)))

end PageSeq

end Silmaril
