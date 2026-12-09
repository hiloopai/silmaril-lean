module

public import Silmaril.Prelude.Defs

/-! # Compressed kernel pages (`Silmaril.Machine.Page`)

`Page h` is a height-indexed binary tree representing `2^h` bytes, designed for
space-efficient in-memory representation of kernel pages.

## Representation

* `Page.uniform b` stores every byte of the page as the value `b` with one
  constructor: a zero page of any size takes O(1) space; `NOT` of a uniform page
  stays uniform.
* `Page.branch left right` stores the left and right halves separately; valid at
  height `h + 1`, each half a `Page h` (representing `2^h` bytes).

The smart constructor `Page.mkBranch` collapses a branch of two identical
uniforms back to a uniform, maintaining the invariant that equal-uniform
siblings never appear together.

## Read / update

* **`Page.read p i`** returns byte at Nat index `i` (meaningful when `i < 2^h`).
  `Page.readFin` is the public `Fin (2^h)`-indexed form.
* **`Page.update p i v`** returns a new page with byte `i` set to `v`.
  Copy-on-write: a uniform page is split into two uniform halves before updating
  one side. The returned tree is normalised (smart constructor on the way back).

## Structural cost

`Page.nodeCount` counts `uniform` and `branch` constructors. For a fully
uniform page, `nodeCount = 1`. A sparse update from a uniform page at height `h`
creates exactly `2*h + 1` nodes when the written value differs from the original
(one new `branch` + one unchanged `uniform` per level, plus the final `uniform`
leaf). Dense pages can have up to `2^(h+1) - 1` nodes; we do **not** claim
sublinear cost in the dense case.

## Logical operations

`Page.xor`, `Page.and`, `Page.or`, `Page.not` traverse only stored nodes,
never the virtual `2^h` bytes. `uniform` absorbs the other operand, keeping the
result compressed when possible.

## Leaf granularity choice

The leaf is a single byte (`Page 0 = uniform b`, one `UInt8`). Alternatives:
- **Packed Nat leaf** (as in `KBytes`): better kernel performance for large
  sequential reads/writes on dense pages, but proofs require Nat pack/unpack
  arithmetic and the kernel overhead grows with chunk size.
- **Larger leaf** (e.g. 4 KiB at height 12): reduces tree depth for byte-level
  random access but complicates the uniform-collapsing invariant.
- **Single-byte leaf** (this design): simplest proofs, kernel-checkable by
  `decide +kernel` on small to medium pages, correct uniform invariant. The
  grounding in `KBytes` results is deferred; the tradeoff is documented and
  the approach is chosen for auditability over raw performance.

## Standard page sizes

| Alias      | Height | Bytes          |
|------------|--------|----------------|
| `Page512`  | 9      | 512            |
| `Page1K`   | 10     | 1,024          |
| `Page2K`   | 11     | 2,048          |
| `Page4K`   | 12     | 4,096          |
| `Page64K`  | 16     | 65,536         |
| `Page1M`   | 20     | 1,048,576      |
| `Page1G`   | 30     | 1,073,741,824  |

## Decompose / recompose

`Page.left` and `Page.right` extract the two halves of a `Page (h + 1)` as
`Page h` trees (a uniform page yields equal uniform halves). `Page.compose`
(= `mkBranch`) reassembles them, preserving compression. The semantic roundtrip
is `(compose p.left p.right).read i = p.read i` for all `i < 2^(h+1)`.

## Note on the `PageLike` interface

This module is standalone. When task 5a3d1761's `PageLike` interface lands, the
integration seam is a `PageLike` instance for each concrete alias type.
-/

@[expose] public section

namespace Silmaril.Machine.Page

/-! ## Core type -/

-- `Page` is both this namespace and the type: the full names `Silmaril.Machine.Page.Page.*`
-- are kept for compatibility and so dot notation (`p.read`) resolves, as in
-- `Silmaril.Machine.Page.Packed.Defs`.
set_option linter.dupNamespace false in
/-- A height-`h` page representing `2^h` bytes.
- `uniform b` compresses all `2^h` bytes to the single value `b`.
- `branch left right` splits the page into two halves, each a `Page h`. -/
inductive Page : Nat → Type where
  /-- All `2^h` bytes equal `b`. Valid at any height. -/
  | uniform {h : Nat} (b : UInt8) : Page h
  /-- Two halves, each a `Page h`; together a `Page (h + 1)`. -/
  | branch {h : Nat} (left right : Page h) : Page (h + 1)
  deriving Inhabited

/-! ## Smart constructor -/

set_option linter.dupNamespace false in
/-- Build a `Page (h + 1)` from two halves. Collapses two identical uniform
halves into a single uniform (the normalization rule). -/
def Page.mkBranch {h : Nat} (l r : Page h) : Page (h + 1) :=
  match l, r with
  | .uniform bl, .uniform br => if bl == br then .uniform bl else .branch l r
  | _, _ => .branch l r

/-! ## Read -/

set_option linter.dupNamespace false in
/-- Byte at Nat index `i` (meaningful when `i < 2^h`; out-of-range reads are
unspecified but total). -/
def Page.read : {h : Nat} → Page h → Nat → UInt8
  | _, .uniform b, _ => b
  | h + 1, .branch l r, i =>
    if i < 2 ^ h then l.read i else r.read (i - 2 ^ h)

set_option linter.dupNamespace false in
/-- Public `Fin`-indexed read. -/
def Page.readFin {h : Nat} (p : Page h) (i : Fin (2 ^ h)) : UInt8 :=
  p.read i.val

/-! ## Update (copy-on-write) -/

set_option linter.dupNamespace false in
/-- Set byte `i` to `v`. Copies only the path from root to the updated leaf,
splitting uniform nodes lazily. Returns a normalised page. -/
def Page.update : {h : Nat} → Page h → Nat → UInt8 → Page h
  | 0, _, _, v => .uniform v
  | h + 1, .uniform b, i, v =>
    if i < 2 ^ h
      then Page.mkBranch ((.uniform b : Page h).update i v) (.uniform b)
      else Page.mkBranch (.uniform b) ((.uniform b : Page h).update (i - 2 ^ h) v)
  | h + 1, .branch l r, i, v =>
    if i < 2 ^ h
      then Page.mkBranch (l.update i v) r
      else Page.mkBranch l (r.update (i - 2 ^ h) v)

set_option linter.dupNamespace false in
/-- Public `Fin`-indexed update. -/
def Page.updateFin {h : Nat} (p : Page h) (i : Fin (2 ^ h)) (v : UInt8) : Page h :=
  p.update i.val v

/-! ## Logical operations (no eager traversal) -/

set_option linter.dupNamespace false in
/-- Bitwise NOT: flips every byte. Preserves uniform compression.
Uses `mkBranch` on `branch` pages to restore normalization after recursion
(e.g. NOT(branch (uniform b) (uniform b)) folds back to uniform (~~~b)). -/
def Page.not : {h : Nat} → Page h → Page h
  | _, .uniform b => .uniform (~~~b)
  | h + 1, .branch l r => Page.mkBranch (h := h) l.not r.not

set_option linter.dupNamespace false in
/-- Bitwise XOR of two pages. Uniform × Uniform compresses immediately;
mixed cases use `mkBranch` to re-normalise after recursion. -/
def Page.xor : {h : Nat} → Page h → Page h → Page h
  | _, .uniform a, .uniform b => .uniform (a ^^^ b)
  | h + 1, .uniform a, .branch l r =>
      Page.mkBranch (h := h) (Page.xor (.uniform a) l) (Page.xor (.uniform a) r)
  | h + 1, .branch l r, .uniform b =>
      Page.mkBranch (h := h) (Page.xor l (.uniform b)) (Page.xor r (.uniform b))
  | h + 1, .branch l r, .branch l' r' =>
      Page.mkBranch (h := h) (Page.xor l l') (Page.xor r r')

set_option linter.dupNamespace false in
/-- Bitwise AND of two pages. -/
def Page.and : {h : Nat} → Page h → Page h → Page h
  | _, .uniform a, .uniform b => .uniform (a &&& b)
  | h + 1, .uniform a, .branch l r =>
      Page.mkBranch (h := h) (Page.and (.uniform a) l) (Page.and (.uniform a) r)
  | h + 1, .branch l r, .uniform b =>
      Page.mkBranch (h := h) (Page.and l (.uniform b)) (Page.and r (.uniform b))
  | h + 1, .branch l r, .branch l' r' =>
      Page.mkBranch (h := h) (Page.and l l') (Page.and r r')

set_option linter.dupNamespace false in
/-- Bitwise OR of two pages. -/
def Page.or : {h : Nat} → Page h → Page h → Page h
  | _, .uniform a, .uniform b => .uniform (a ||| b)
  | h + 1, .uniform a, .branch l r =>
      Page.mkBranch (h := h) (Page.or (.uniform a) l) (Page.or (.uniform a) r)
  | h + 1, .branch l r, .uniform b =>
      Page.mkBranch (h := h) (Page.or l (.uniform b)) (Page.or r (.uniform b))
  | h + 1, .branch l r, .branch l' r' =>
      Page.mkBranch (h := h) (Page.or l l') (Page.or r r')

/-! ## Common utilities -/

set_option linter.dupNamespace false in
/-- Zero page (all bytes 0). Valid at any height. -/
def Page.zero {h : Nat} : Page h := .uniform 0

set_option linter.dupNamespace false in
/-- Zero-out a page, returning `uniform 0`. -/
def Page.clear {h : Nat} (_ : Page h) : Page h := .zero

set_option linter.dupNamespace false in
/-- Structural node count: the number of `uniform` and `branch` constructors.
A `uniform` page costs 1; a `branch` page costs 1 + left + right.
A sparse update from a `uniform` page at height `h` creates at most `2*h + 1` nodes
(one `branch` and one new `uniform` leaf per level, plus the final byte leaf). -/
def Page.nodeCount : {h : Nat} → Page h → Nat
  | _, .uniform _ => 1
  | _, .branch l r => 1 + l.nodeCount + r.nodeCount

/-! ## Standard page-size aliases -/

/-- 512-byte page (height 9). -/
abbrev Page512 := Page 9
/-- 1 KiB page (height 10). -/
abbrev Page1K  := Page 10
/-- 2 KiB page (height 11). -/
abbrev Page2K  := Page 11
/-- 4 KiB page (height 12, the most common kernel page size). -/
abbrev Page4K  := Page 12
/-- 64 KiB page (height 16). -/
abbrev Page64K := Page 16
/-- 1 MiB page (height 20). -/
abbrev Page1M  := Page 20
/-- 1 GiB region (height 30). -/
abbrev Page1G  := Page 30

/-! ## Operator instances on concrete page sizes

Instances are provided on each named alias, not as a blanket `instance {h}`
on all heights. The `{h}` blanket would populate the global instance table
with an overlap-free but resolution-ambiguous family; concrete instances are
unambiguous and keep the global table clean.

All seven widths (512 B – 1 GiB) get `HXor`, `HAnd`, `HOr`, `Complement`.
-/

/-- Operator instances for `Page512`. -/
instance : HXor Page512 Page512 Page512 where hXor := Page.xor
instance : HAnd Page512 Page512 Page512 where hAnd := Page.and
instance : HOr  Page512 Page512 Page512 where hOr  := Page.or
instance : Complement Page512 where complement := Page.not

/-- Operator instances for `Page1K`. -/
instance : HXor Page1K Page1K Page1K where hXor := Page.xor
instance : HAnd Page1K Page1K Page1K where hAnd := Page.and
instance : HOr  Page1K Page1K Page1K where hOr  := Page.or
instance : Complement Page1K where complement := Page.not

/-- Operator instances for `Page2K`. -/
instance : HXor Page2K Page2K Page2K where hXor := Page.xor
instance : HAnd Page2K Page2K Page2K where hAnd := Page.and
instance : HOr  Page2K Page2K Page2K where hOr  := Page.or
instance : Complement Page2K where complement := Page.not

/-- Operator instances for `Page4K` (most common kernel page). -/
instance : HXor Page4K Page4K Page4K where hXor := Page.xor
instance : HAnd Page4K Page4K Page4K where hAnd := Page.and
instance : HOr  Page4K Page4K Page4K where hOr  := Page.or
instance : Complement Page4K where complement := Page.not

/-- Operator instances for `Page64K`. -/
instance : HXor Page64K Page64K Page64K where hXor := Page.xor
instance : HAnd Page64K Page64K Page64K where hAnd := Page.and
instance : HOr  Page64K Page64K Page64K where hOr  := Page.or
instance : Complement Page64K where complement := Page.not

/-- Operator instances for `Page1M`. -/
instance : HXor Page1M Page1M Page1M where hXor := Page.xor
instance : HAnd Page1M Page1M Page1M where hAnd := Page.and
instance : HOr  Page1M Page1M Page1M where hOr  := Page.or
instance : Complement Page1M where complement := Page.not

/-- Operator instances for `Page1G` (1 GiB region). -/
instance : HXor Page1G Page1G Page1G where hXor := Page.xor
instance : HAnd Page1G Page1G Page1G where hAnd := Page.and
instance : HOr  Page1G Page1G Page1G where hOr  := Page.or
instance : Complement Page1G where complement := Page.not

/-! ## Decompose and recompose -/

set_option linter.dupNamespace false in
/-- Left half of a `Page (h + 1)` as a `Page h`. A uniform page yields a
uniform half (no splitting). -/
def Page.left : {h : Nat} → Page (h + 1) → Page h
  | _, .uniform b => .uniform b
  | _, .branch l _ => l

set_option linter.dupNamespace false in
/-- Right half of a `Page (h + 1)` as a `Page h`. -/
def Page.right : {h : Nat} → Page (h + 1) → Page h
  | _, .uniform b => .uniform b
  | _, .branch _ r => r

set_option linter.dupNamespace false in
/-- Recompose two halves. Uses `mkBranch` to restore normalization. -/
def Page.compose {h : Nat} (l r : Page h) : Page (h + 1) :=
  Page.mkBranch l r

end Silmaril.Machine.Page
