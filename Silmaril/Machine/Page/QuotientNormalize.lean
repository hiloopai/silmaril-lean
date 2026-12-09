module

public import Silmaril.Machine.Page.Quotient
public import Silmaril.Machine.Page.Normalize
import Silmaril.Proofs.Machine.Page.QuotientNormalize

/-! # Bridge: `Page.Equiv` ↔ `normalize` and `PageQ h ≃ CanonicalPage h`

Connects the read-pointwise quotient (`Silmaril.Machine.Page.Quotient`, #6742) with
the canonical-form subtype (`Silmaril.Machine.Page.Normalize`, #6749).

## Background

There are two ways to quotient `Page h` by semantic equality (same bytes everywhere):

1. **`PageQ h`** — `Page h / Page.Equiv`, the type quotient.  Every element is an
   equivalence class of compressed trees that read identically.

2. **`CanonicalPage h`** — `{ p : Page h // Normal p }`, the normal-form subtype.
   Each semantic class has a unique normal representative produced by `normalize`.

This module proves they are the same thing.

## Main results

| Name | Statement |
|------|-----------|
| `equiv_iff_normalize_eq` | `Page.Equiv p q ↔ normalize p = normalize q` |
| `pageQEquivCanonical`    | `PageQ h ≃ CanonicalPage h` |

### `equiv_iff_normalize_eq`

```lean
theorem equiv_iff_normalize_eq {h : Nat} (p q : Page h) :
    Page.Equiv p q ↔ normalize p = normalize q
```

Proof sketch:
- LHS unfolds to `∀ i : Fin (2^h), p.readFin i = q.readFin i` (i.e. `p.read i.val = q.read i.val`).
- RHS is `normalize_eq_iff_reads`: `normalize p = normalize q ↔ ∀ i < 2^h, p.read i = q.read i`.
- The two quantifiers over `Fin (2^h)` and `{ i // i < 2^h }` are interchangeable.

### `pageQEquivCanonical`

```lean
def pageQEquivCanonical (h : Nat) : PageQ h ≃ CanonicalPage h
```

Proof sketch:
- Forward: `Quotient.lift CanonicalPage.fromRaw`.  Well-defined: if `Page.Equiv p q` then
  `normalize p = normalize q` (by `equiv_iff_normalize_eq`), so `fromRaw p = fromRaw q`
  (by `Subtype.ext`).
- Backward: `fun cp => Quotient.mk (pageSetoid h) cp.val`.
- Left inverse: for any `p`, `⟦normalize p⟧ = ⟦p⟧` because `normalize (normalize p) = normalize p`
  implies `Page.Equiv (normalize p) p`.
- Right inverse: for any `cp : CanonicalPage h`, `normalize cp.val = cp.val`
  because `cp.property : Normal cp.val`.

## Usage

Downstream modules that need both the quotient API and the canonical-form API can import
this module to convert freely between `PageQ h` and `CanonicalPage h`.

```lean
-- Convert a quotient element to its canonical representative:
pageQEquivCanonical h |>.toFun : PageQ h → CanonicalPage h

-- Convert a canonical page to a quotient class:
pageQEquivCanonical h |>.invFun : CanonicalPage h → PageQ h
```
-/

@[expose] public section

namespace Silmaril.Machine.Page

open Silmaril.Machine (CanonicalPage)

/-- `Page.Equiv p q` holds iff `normalize p = normalize q`.

Two compressed pages are semantically equal iff they have the same canonical
representative under `normalize`. -/
theorem equiv_iff_normalize_eq {h : Nat} (p q : Page h) :
    Equiv p q ↔ normalize p = normalize q :=
  Silmaril.Proofs.Machine.Page.Bridge.equiv_iff_normalize_eq p q

/-- `PageQ h ≃ CanonicalPage h`: the quotient of compressed pages by semantic equality
is equivalent to the subtype of canonically-normal pages.

Forward: `Quotient.lift CanonicalPage.fromRaw`.
Backward: embed a canonical page as a quotient class.
Inverse proofs use `equiv_iff_normalize_eq` and idempotency of `normalize`. -/
def pageQEquivCanonical (h : Nat) : PageQ h ≃ CanonicalPage h where
  toFun := Quotient.lift CanonicalPage.fromRaw (fun p q heq =>
    Subtype.ext ((equiv_iff_normalize_eq p q).mp heq))
  invFun cp := Quotient.mk (pageSetoid h) cp.val
  left_inv := by exact (Silmaril.Proofs.Machine.Page.Bridge.pageQEquivCanonical h).left_inv
  right_inv := by exact (Silmaril.Proofs.Machine.Page.Bridge.pageQEquivCanonical h).right_inv

end Silmaril.Machine.Page
