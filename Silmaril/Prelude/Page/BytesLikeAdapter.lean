module

public import Silmaril.Prelude.Page.Defs
public import Silmaril.Prelude.Bytes.Like

/-! # `BytesLike` bridge for `PageLike`

Any `PageLike P n` has a canonical byte spelling: `p` denotes exactly
`PageLike.toList p`.  This module exposes that bridge as **named defs**;
there is **no blanket global `BytesLike P` instance**.

Callers opt in with a local instance:

```lean
local instance : BytesLike P := PageLike.pageBytesLike
```

The policy instances (`Functional`, `BytesToList`, `Total`) are then
available as named constructors and can be brought in similarly:

```lean
local instance : BytesLike.Functional P := PageLike.pageFunctional
local instance : BytesLike.BytesToList P := PageLike.pageBytesToList
-- BytesLike.Total follows automatically from BytesToList
```

## Why no global instance?

A blanket `instance [PageLike P n] : BytesLike P` would silently apply to
every `PageLike` type, potentially shadowing a type's own more refined
`BytesLike` instance and causing unexpected unification failures elsewhere.
Explicit opt-in keeps the typeclass graph unambiguous.

## Policies that hold for all `PageLike` instances

- **`PageLike.pageFunctional`**: each page has exactly one byte spelling.
- **`PageLike.pageBytesToList`**: `toByteList p = PageLike.toList p`.
- **`BytesLike.Total`**: follows from `pageBytesToList` via
  `BytesLike.instTotalOfBytesToList`.

## Policies that do NOT hold in general

- **`BytesLike.Injective`**: requires extensionality (`PageLike.Equiv p q → p = q`).
  Holds for `Fin n → UInt8` and `SizedList n`, but not `KBytesPage n`.
- **`BytesLike.Surjective`**: every list of length `n` would need a preimage.
-/

@[expose] public section

namespace Silmaril

universe u

namespace PageLike

variable {P : Type u} {n : Nat} [PageLike P n]

/-- The canonical page-bytes `BytesLike` bridge: `p` denotes exactly
`PageLike.toList p`.

This is a **named def, not a global instance**.  Callers opt in with:
```lean
local instance : BytesLike P := PageLike.pageBytesLike
``` -/
@[reducible] def pageBytesLike : BytesLike P where
  denote p bs := bs = toList p

/-! The section below brings `pageBytesLike` into scope as the local
`BytesLike P` instance so that the return types of `pageFunctional` and
`pageBytesToList` elaborate to the right specialisations without requiring
`@`-qualified type annotations at call sites. -/

section WithPBL

local instance : BytesLike P := pageBytesLike

/-- Under `pageBytesLike`, each page has exactly one byte spelling (its
`toList`).  Bring into scope with:
```lean
local instance : BytesLike.Functional P := PageLike.pageFunctional
``` -/
theorem pageFunctional : BytesLike.Functional P where
  functional _ _ _ h₁ h₂ := h₁.trans h₂.symm

/-- Under `pageBytesLike`, `toByteList p = PageLike.toList p`.  Bring into
scope with:
```lean
local instance : BytesLike.BytesToList P := PageLike.pageBytesToList
``` -/
@[reducible] def pageBytesToList : BytesLike.BytesToList P where
  toByteList p := toList p
  sound _ := rfl

/-- `BytesLike.Equiv p q ↔ PageLike.Equiv p q`:
both state that `p` and `q` carry the same bytes at every position.

Proved with `pageBytesLike` as the ambient `BytesLike P`. -/
theorem page_bytesLike_equiv_iff_page_equiv {p q : P} :
    BytesLike.Equiv p q ↔ Equiv p q :=
  Iff.trans
    ⟨fun h => (h (toList p)).mp rfl,
     fun h _bs => ⟨fun hbs => hbs.trans h, fun hbs => hbs.trans h.symm⟩⟩
    equiv_iff_toList_eq.symm

end WithPBL

end PageLike

end Silmaril
