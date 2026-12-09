module

public import Silmaril.Prelude.Page.Thms
public import Silmaril.Prelude.Tokens.Thms

/-! # Generic page-collection interface

`PageColl C P n` is a uniform `size` / `get?` / `toList` interface for indexed
collections of `PageLike P n` pages.  Instances are provided for:

| Backing | Access | Alloc |
|---------|--------|-------|
| `List P` | O(i) `get?` | cons |
| `Array P` | O(1) `get?` (native) | amortised push |
| `KTokens P` | O(log size) | balanced left-join |

## Motivation

SQLite page management and compressed page tree bridges (task 135bb171) need
O(1) random access to page metadata.  `Array P` satisfies that; `KTokens P`
offers O(log size) access but balanced allocation.  `PageColl` lets framing
code, testing, and integration stay generic over the backing store.

## Laws

`size_eq c` and `get?_eq c i` connect `size`/`get?` to `toList`.  All
instances satisfy these laws with `rfl` (the law follows directly from the
definition of `size` and `get?`).
-/

@[expose] public section

namespace Silmaril

universe u v

/-- A collection `C` whose elements are `PageLike P n` pages. -/
class PageColl (C : Type u) (P : Type v) (n : outParam Nat) [PageLike P n] where
  /-- Number of pages in the collection. -/
  size : C → Nat
  /-- Page at index `i`, or `none` if out of bounds. -/
  get? : C → Nat → Option P
  /-- All pages, in order. -/
  toList : C → List P
  /-- `size` agrees with `toList` length. -/
  size_eq : ∀ c : C, size c = (toList c).length
  /-- `get?` agrees with list indexing on `toList`. -/
  get?_eq : ∀ (c : C) (i : Nat), get? c i = (toList c)[i]?

namespace PageColl

variable {C : Type u} {P : Type v} {n : Nat} [PageLike P n] [inst : PageColl C P n]

/-- `get? c i = none` exactly when `i ≥ size c`. -/
theorem get?_none_iff (c : C) (i : Nat) : inst.get? c i = none ↔ inst.size c ≤ i := by
  rw [inst.get?_eq, inst.size_eq]
  simp only [List.getElem?_eq_none_iff]

/-- `get? c i = some _` exactly when `i < size c`. -/
theorem get?_isSome_iff (c : C) (i : Nat) : (inst.get? c i).isSome ↔ i < inst.size c := by
  rw [Option.isSome_iff_ne_none, ne_eq, get?_none_iff]; omega

end PageColl

/-! ## `List P` instance

`size = length`, `get? = List.getElem?`, `toList = id`. All laws are `rfl`. -/

instance instPageCollList {P : Type v} {n : Nat} [PageLike P n] :
    PageColl (List P) P n where
  size := List.length
  get? c i := c[i]?
  toList := id
  size_eq _ := rfl
  get?_eq _ _ := rfl

/-! ## `Array P` instance

`size = Array.size` (native O(1)), `get? = Array.getElem?` (native O(1)),
`toList = Array.toList`.  Laws:
- `size_eq c : c.size = c.toList.length` by `Array.size_eq_length_toList`.
- `get?_eq c i : c[i]? = c.toList[i]?` by `Array.getElem?_toList`. -/

instance instPageCollArray {P : Type v} {n : Nat} [PageLike P n] :
    PageColl (Array P) P n where
  size c := c.size
  get? c i := c[i]?
  toList c := c.toList
  size_eq _ := Array.size_eq_length_toList
  get?_eq _ _ := Array.getElem?_toList.symm

/-! ## `KTokens P` instance

`size = KTokens.size`, `get? = KTokens.get?`, `toList = KTokens.toList`.
Laws follow from `KTokens.size_eq` and `KTokens.get?_eq`. -/

instance instPageCollKTokens {P : Type v} {n : Nat} [PageLike P n] :
    PageColl (KTokens P) P n where
  size := KTokens.size
  get? c i := c.get? i
  toList := KTokens.toList
  size_eq := KTokens.size_eq
  get?_eq := KTokens.get?_eq

end Silmaril
