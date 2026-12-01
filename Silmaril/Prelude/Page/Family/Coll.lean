module

public import Silmaril.Prelude.Page.Family.Thms
public import Silmaril.Prelude.Pages.Coll

/-! # `PageSeq` as a `PageColl`

Wires the count-indexed page sequence (`PageSeq P h c`) into the shared
`PageColl` interface from `Silmaril.Prelude.Pages.Coll`.

## Instance

`PageSeq P h c` satisfies `PageColl (PageSeq P h c) (P h) (2^h)`:

| `PageColl` field | `PageSeq` mapping |
|-----------------|------------------|
| `size s`        | `c` (the count field) |
| `get? s i`      | `some (s.pages ⟨i, _⟩)` if `i < c`, else `none` |
| `toList s`      | `List.ofFn s.pages` |
| `size_eq`       | `List.length_ofFn` |
| `get?_eq`       | `List.getElem?_eq_getElem` / `List.getElem?_eq_none` |

## Denotation bridge

`PageSeq.toBytes` and the byte-flat view of `PageColl.toList` agree:
`s.toBytes = List.flatten ((PageColl.toList s).map PageLike.toList)`.

This connects the flatness theorems in `Silmaril.Prelude.Page.Family.Thms`
(which are stated in terms of `PageSeq.toBytes`) to code that consumes
`PageColl` collections.
-/

@[expose] public section

namespace Silmaril

universe u
variable {P : Nat → Type u} [PageFamily P] {h c : Nat}

/-! ## `PageColl` instance for `PageSeq` -/

/-- `PageSeq P h c` is a `PageColl` with page type `P h` and page size `2^h`.

`size` is the count `c`; `get?` indexes via `Fin`; `toList` is `List.ofFn`.
Both laws (`size_eq` and `get?_eq`) follow from `List.length_ofFn` and
`List.getElem?_eq_getElem` / `List.getElem?_eq_none`. -/
instance instPageCollPageSeq : PageColl (PageSeq P h c) (P h) (2^h) where
  size _ := c
  get? s i := if hlt : i < c then some (s.pages ⟨i, hlt⟩) else none
  toList s := List.ofFn s.pages
  size_eq _ := (List.length_ofFn _).symm
  get?_eq := fun s i => by
    by_cases hlt : i < c
    · rw [dif_pos hlt,
          List.getElem?_eq_getElem (List.length_ofFn s.pages ▸ hlt),
          List.getElem_ofFn]
    · rw [dif_neg hlt,
          List.getElem?_eq_none (List.length_ofFn s.pages ▸ Nat.le_of_not_lt hlt)]

/-! ## Structural agreement theorems -/

/-- The page count in `PageColl` equals the count field. -/
theorem PageSeq.coll_size_eq (s : PageSeq P h c) :
    PageColl.size s = c := rfl

/-- `PageColl.toList` for a `PageSeq` is `List.ofFn` of its pages. -/
theorem PageSeq.coll_toList_eq (s : PageSeq P h c) :
    PageColl.toList s = List.ofFn s.pages := rfl

/-- **Order agreement**: `PageColl.get?` at any in-bounds index returns the page.

For `i < c`, `get? s i = some (s.pages ⟨i, hi⟩)`.
This is the pointwise bridge between `PageColl.get?` and `PageSeq.pages`. -/
theorem PageSeq.coll_get?_eq (s : PageSeq P h c) {i : Nat} (hi : i < c) :
    PageColl.get? s i = some (s.pages ⟨i, hi⟩) := dif_pos hi

/-! ## Denotation bridge theorems -/

/-- **Denotation bridge**: `PageSeq.toBytes` equals the flat join of per-page
byte lists in `PageColl.toList` order.

Connects the flatness theorem `PageSeq.length_toBytes` and read-agreement
`PageSeq.get_eq_toBytes` (from `Thms`) to consumers that reason about
`PageColl`-structured collections. -/
theorem PageSeq.toBytes_eq_coll_flatten (s : PageSeq P h c) :
    s.toBytes = List.flatten ((PageColl.toList s).map PageLike.toList) := by
  simp [PageSeq.toBytes, PageSeq.coll_toList_eq, List.map_ofFn]

/-- **Framing length**: the flat byte count equals `PageColl.size s * 2^h`. -/
theorem PageSeq.toBytes_length_coll (s : PageSeq P h c) :
    s.toBytes.length = PageColl.size s * 2^h := by
  rw [PageSeq.length_toBytes, PageSeq.coll_size_eq]

end Silmaril
