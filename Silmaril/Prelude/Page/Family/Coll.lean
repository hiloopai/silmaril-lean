module

public import Silmaril.Prelude.Page.Family.Thms
public import Silmaril.Prelude.Pages.Coll
public import Silmaril.Prelude.Pages.Thms

/-! # `PageSeq` as a `PageColl`, and `FramedKBytes` integration

## `PageSeq` → `PageColl`

Wires the count-indexed page sequence (`PageSeq Fam h c`) into the shared
`PageColl` interface from `Silmaril.Prelude.Pages.Coll`.

| `PageColl` field | `PageSeq` mapping |
|-----------------|------------------|
| `size s`        | `c` (the count field, O(1)) |
| `get? s i`      | `some (s.pages ⟨i, _⟩)` if `i < c`, else `none` (O(1)) |
| `toList s`      | `List.ofFn s.pages` (specification only) |
| `size_eq`       | `List.length_ofFn.symm` (term mode) |
| `get?_eq`       | `List.getElem?_ofFn.symm` (term mode; args implicit, inferred from goal) |

The `List.ofFn` view is specification-only: `size` and `get?` go directly
through the `Fin`-indexed `pages` accessor without constructing a list.

## Naming note

The section variable for the page family is `Fam : Nat → Type u` (not `P`),
because `PageColl (C : Type u) (P : Type v) (n : outParam Nat)` has `P` as an
explicit (non-`outParam`) parameter.  The checker cannot infer `P` from `C`
alone, so every call site must provide `(P := Fam h)` explicitly.  Using `Fam`
removes the additional risk of `P` shadowing the class parameter name.

## Denotation bridge

`PageSeq.toBytes` and the byte-flat view of `PageColl.toList` agree:
`s.toBytes = List.flatten ((PageColl.toList (P := Fam h) s).map PageLike.toList)`.

## `FramedKBytes` integration

`FramedKBytes (2^h)` splits a `KBytes` into pages of `2^h` bytes, stored
in a `KTokens (KBytesPage (2^h))`.  `PageSeq.ofFramed` constructs a
count-indexed `PageSeq` from such a framing (count = `KTokens.size f.pages`)
and `PageSeq.ofFramed_toBytes` proves the flat denotations agree:

```
(PageSeq.ofFramed h f).toBytes
  = List.flatten ((KTokens.toList f.pages).map PageLike.toList)
```

The `ofFramed` section uses `KTokens.size`/`KTokens.toList` directly to avoid
needing to supply `(P := ...)` on `PageColl` projections applied to the
`KTokens (KBytesPage (2^h))` backing store.
-/

@[expose] public section

namespace Silmaril

universe u
-- `Fam` avoids shadowing `PageColl`'s class parameter `P : Type v`.
variable {Fam : Nat → Type u} [PageFamily Fam] {h c : Nat}

/-! ## `PageColl` instance for `PageSeq` -/

/-- `PageSeq Fam h c` is a `PageColl` with page type `Fam h` and page size `2^h`.

`size` returns the count `c` (O(1)); `get?` adds a bounds check and delegates
to `s.pages ⟨i, _⟩` — complexity depends on the backing `PageFamily`; `toList`
is `List.ofFn` (specification-only).

Laws use term-mode proofs: `size_eq s := List.length_ofFn.symm` and
`get?_eq s i := List.getElem?_ofFn.symm`.  Both lemmas have all-implicit args
that Lean infers from the expected type; no tactic blocks in the instance body.

**Call sites must pass `(P := Fam h)` explicitly** because `P` is not an
`outParam` of `PageColl` and cannot be inferred from `C = PageSeq Fam h c`
alone. -/
instance instPageCollPageSeq : PageColl (PageSeq Fam h c) (Fam h) (2^h) where
  size _ := c
  get? s i := if hlt : i < c then some (s.pages ⟨i, hlt⟩) else none
  toList s := List.ofFn s.pages
  size_eq _ := List.length_ofFn.symm
  get?_eq _ _ := List.getElem?_ofFn.symm

/-! ## Structural agreement theorems -/

/-- The page count in `PageColl` equals the count field (holds definitionally). -/
theorem PageSeq.coll_size_eq (s : PageSeq Fam h c) :
    PageColl.size (P := Fam h) s = c := rfl

/-- `PageColl.toList` for a `PageSeq` is `List.ofFn` of its pages. -/
theorem PageSeq.coll_toList_eq (s : PageSeq Fam h c) :
    PageColl.toList (P := Fam h) s = List.ofFn s.pages := rfl

/-- **Order agreement**: `PageColl.get?` at any in-bounds index returns the page.

For `i < c`, `get? s i = some (s.pages ⟨i, hi⟩)`.
This is the pointwise bridge between `PageColl.get?` and `PageSeq.pages`. -/
theorem PageSeq.coll_get?_eq (s : PageSeq Fam h c) {i : Nat} (hi : i < c) :
    PageColl.get? (P := Fam h) s i = some (s.pages ⟨i, hi⟩) := dite_eq_left hi

/-! ## Denotation bridge theorems -/

/-- **Denotation bridge**: `PageSeq.toBytes` equals the flat join of per-page
byte lists in `PageColl.toList` order. -/
theorem PageSeq.toBytes_eq_coll_flatten (s : PageSeq Fam h c) :
    s.toBytes = List.flatten ((PageColl.toList (P := Fam h) s).map PageLike.toList) := by
  simp only [PageSeq.toBytes, PageSeq.coll_toList_eq, List.map_ofFn]
  rfl

/-- **Framing length**: the flat byte count equals `PageColl.size s * 2^h`. -/
theorem PageSeq.toBytes_length_coll (s : PageSeq Fam h c) :
    s.toBytes.length = PageColl.size (P := Fam h) s * 2^h := by
  rw [PageSeq.length_toBytes, PageSeq.coll_size_eq]

/-! ## `FramedKBytes` integration -/

/-- The KBytesPage family: each height `k` corresponds to `KBytesPage (2^k)`.

This instance makes `PageSeq (fun k => KBytesPage (2^k)) h c` well-typed:
the page type at height `h` is `KBytesPage (2^h)`, which is `PageLike` with
exactly `2^h` bytes. -/
instance instPageFamilyKBytesPage : PageFamily (fun k => KBytesPage (2^k)) where
  inst k := (inferInstance : PageLike (KBytesPage (2^k)) (2^k))

/-- Construct a count-indexed `PageSeq` from a `FramedKBytes (2^h)`.

The count is `KTokens.size f.pages`; each page is fetched via
`KTokens.get?` (O(log n) tree access) — no list materialisation at
construction time.  Does not re-frame, re-pad, or slice. -/
def PageSeq.ofFramed (h : Nat) (f : FramedKBytes (2^h)) :
    PageSeq (fun k => KBytesPage (2^k)) h (KTokens.size f.pages) where
  pages := fun i =>
    have hlt : i.val < (KTokens.toList f.pages).length :=
      KTokens.size_eq f.pages ▸ i.isLt
    have hget : KTokens.get? f.pages i.val = some ((KTokens.toList f.pages)[i.val]'hlt) := by
      rw [KTokens.get?_eq f.pages i.val]; exact List.getElem?_eq_getElem hlt
    (KTokens.get? f.pages i.val).get (hget ▸ rfl)

/-- The page count of `PageSeq.ofFramed h f` equals `KTokens.size f.pages`. -/
theorem PageSeq.ofFramed_size (h : Nat) (f : FramedKBytes (2^h)) :
    PageColl.size (P := KBytesPage (2^h)) (PageSeq.ofFramed h f) = KTokens.size f.pages := rfl

/-- **Denotation agreement**: the flat byte denotation of `PageSeq.ofFramed h f`
equals the flat join of per-page bytes from the framing, in page order. -/
theorem PageSeq.ofFramed_toBytes (h : Nat) (f : FramedKBytes (2^h)) :
    (PageSeq.ofFramed h f).toBytes =
        List.flatten ((KTokens.toList f.pages).map PageLike.toList) := by
  rw [toBytes_eq_coll_flatten, coll_toList_eq]
  congr 1
  apply List.ext_getElem
  · simp [List.length_ofFn, List.length_map, KTokens.size_eq]
  · intro i hi1 hi2
    have h_i : i < KTokens.size f.pages := by
      have hlen := List.length_ofFn (f := (PageSeq.ofFramed h f).pages)
      simp only [List.length_map] at hi1; omega
    have hlt : i < (KTokens.toList f.pages).length := KTokens.size_eq f.pages ▸ h_i
    have hget : KTokens.get? f.pages i = some ((KTokens.toList f.pages)[i]'hlt) := by
      rw [KTokens.get?_eq f.pages i]; exact List.getElem?_eq_getElem hlt
    simp [List.getElem_ofFn, List.getElem_map, PageSeq.ofFramed, hget]

/-- **Framing length via PageSeq**: the byte count of `PageSeq.ofFramed h f`
equals `KTokens.size f.pages * 2^h`. -/
theorem PageSeq.ofFramed_toBytes_length (h : Nat) (f : FramedKBytes (2^h)) :
    (PageSeq.ofFramed h f).toBytes.length = KTokens.size f.pages * 2^h :=
  PageSeq.length_toBytes (PageSeq.ofFramed h f)

end Silmaril
