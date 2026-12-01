module

public import Silmaril.Prelude.Page.Family.Thms
public import Silmaril.Prelude.Pages.Coll
public import Silmaril.Prelude.Pages.Thms

/-! # `PageSeq` as a `PageColl`, and `FramedKBytes` integration

## `PageSeq` → `PageColl`

Wires the count-indexed page sequence (`PageSeq P h c`) into the shared
`PageColl` interface from `Silmaril.Prelude.Pages.Coll`.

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

## `FramedKBytes` integration

`FramedKBytes (2^h)` splits a `KBytes` into pages of `2^h` bytes, stored
in a `KTokens (KBytesPage (2^h))`.  `PageSeq.ofFramed` constructs a
count-indexed `PageSeq` from such a framing (count = `PageColl.size f.pages`)
and `PageSeq.ofFramed_toBytes` proves the flat denotations agree:

```
(PageSeq.ofFramed h f).toBytes
  = List.flatten ((PageColl.toList f.pages).map PageLike.toList)
```

This exercises the actual `FramedKBytes` byte path through a count-indexed
`PageSeq` without duplicating the slicer, padding, or unframe logic from
`Silmaril.Prelude.Pages`.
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

/-! ## `FramedKBytes` integration -/

/-- The KBytesPage family: each height `k` corresponds to `KBytesPage (2^k)`.

This instance makes `PageSeq (fun k => KBytesPage (2^k)) h c` well-typed:
the page type at height `h` is `KBytesPage (2^h)`, which is `PageLike` with
exactly `2^h` bytes. -/
instance instPageFamilyKBytesPage : PageFamily (fun k => KBytesPage (2^k)) where
  inst k := inferInstance

/-- Construct a count-indexed `PageSeq` from a `FramedKBytes (2^h)`.

The count comes from `PageColl.size f.pages` (the number of pages in the
framing), and each page is taken directly from the framing's page collection
in order. This constructor does **not** re-frame, re-pad, or slice; it only
repackages the existing pages into a `PageSeq` accessor. -/
def PageSeq.ofFramed (h : Nat) (f : FramedKBytes (2^h)) :
    PageSeq (fun k => KBytesPage (2^k)) h (PageColl.size f.pages) where
  pages := fun i =>
    (PageColl.toList f.pages)[i.val]'(PageColl.size_eq f.pages ▸ i.isLt)

/-- The page count of `PageSeq.ofFramed h f` equals `PageColl.size f.pages`. -/
theorem PageSeq.ofFramed_size (h : Nat) (f : FramedKBytes (2^h)) :
    PageColl.size (PageSeq.ofFramed h f) = PageColl.size f.pages := rfl

/-- **Denotation agreement**: the flat byte denotation of `PageSeq.ofFramed h f`
equals the flat join of per-page bytes from the framing, in page order.

This is the checked integration between the Family module's `PageSeq.toBytes`
and the `FramedKBytes` byte stream: both flatten the same pages in the same
order, so the byte contents agree exactly. No slicer, padding, or unframe
logic is duplicated here — `FramedKBytes.round_trip` already covers the
round-trip back to the original `KBytes`. -/
theorem PageSeq.ofFramed_toBytes (h : Nat) (f : FramedKBytes (2^h)) :
    (PageSeq.ofFramed h f).toBytes =
        List.flatten ((PageColl.toList f.pages).map PageLike.toList) := by
  rw [toBytes_eq_coll_flatten, coll_toList_eq]
  simp only [ofFramed]
  congr 1
  apply List.ext_getElem
  · simp [List.length_ofFn, List.length_map, ← PageColl.size_eq]
  · intro i hi1 hi2
    simp [List.getElem_ofFn, List.getElem_map]

/-- **Framing length via PageSeq**: the byte count of `PageSeq.ofFramed h f`
equals `PageColl.size f.pages * 2^h`.

Connects `FramedKBytes`'s page count (via `PageColl`) to the Family module's
flat byte-length formula `c * 2^h`. -/
theorem PageSeq.ofFramed_toBytes_length (h : Nat) (f : FramedKBytes (2^h)) :
    (PageSeq.ofFramed h f).toBytes.length = PageColl.size f.pages * 2^h := by
  rw [PageSeq.length_toBytes, ofFramed_size]

end Silmaril
