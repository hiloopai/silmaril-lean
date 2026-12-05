module

public import Silmaril.Machine.Page.Thms
public import Silmaril.Machine.PageData.Defs
public import Silmaril.Proofs.Machine.Page.Quotient

/-! # `Page.Equiv`, `PageQ`, and `PageQ ≃ PageVal` for compressed kernel pages

This module connects `Silmaril.Machine.Page` (compressed kernel pages, #6712) to
`Silmaril.Machine.PageData.Defs` (`PageVal n = Fin n → UInt8`) via a named
read-pointwise Setoid, its quotient, and a checked `Equiv` to `PageVal`.

## Named read-pointwise Setoid

`Page.Equiv {h} (p q : Page h) : Prop` holds when `p` and `q` read identically
at every byte index:

```
Page.Equiv p q  ↔  ∀ i : Fin (2^h), p.readFin i = q.readFin i
```

`pageSetoid h : Setoid (Page h)` is the named Setoid.  It is **not** a global
`@[instance]`; use `haveI := pageSetoid h` to bring it into local scope, or pass
it explicitly to `@Quotient.mk`/`@Quotient.lift`.

## Quotient type

`PageQ h : Type := Quotient (pageSetoid h)` is the extensional quotient: two pages
are equal in `PageQ h` iff they are `Page.Equiv`-related.

## Update congruence

`updateFin_congr i b heq : Page.Equiv (p.updateFin i b) (q.updateFin i b)` — the
update operation respects `Page.Equiv`.  This is the well-definedness witness for
lifting `PageLike.set` to `PageQ` in a downstream `PageLike (PageQ h)` instance.

## `PageVal` conversions

| Function | Type | Cost |
|---|---|---|
| `Page.toPageVal p` | `Page h → PageVal (2^h)` | O(h) per byte; `p.readFin` |
| `PageVal.toPage f` | `PageVal (2^h) → Page h` | O(2^h); `mkBranch` compression |

Round-trips:
- `toPageVal_toPage f : Page.toPageVal (PageVal.toPage f) = f` — exact equality
- `toPage_toPageVal_equiv p : Page.Equiv p (PageVal.toPage (Page.toPageVal p))` — up to `Equiv`

## Checked `Equiv`

`pageQEquivPageVal h : PageQ h ≃ PageVal (2^h)` — a checked Lean `Equiv`:

```lean
-- forward: quotient lift of Page.toPageVal
-- backward: Quotient.mk ∘ PageVal.toPage
-- left_inv: Quotient.sound (toPage_toPageVal_equiv reversed)
-- right_inv: toPageVal_toPage
```

No `sorry`.  Uses only `propext`, `Classical.choice`, `Quot.sound`.

## API for byte conversion owners

Byte conversion modules (sized List/ByteArray/KBytes) can use:
- `Page.toPageVal : Page h → PageVal (2^h)` as the flat-function bridge
- `Page.Equiv` for correctness proofs without structural equality
- `Quotient.lift Page.toPageVal (fun _ _ h => funext h) : PageQ h → PageVal (2^h)` for quotient-based reasoning

No `PageLike (PageQ h)` instance is added here; that belongs in a downstream PR
that depends on both this module and the `PageLike` bridge (#6734).
-/

@[expose] public section

namespace Silmaril.Machine.Page

open Silmaril.Proofs.Machine.Page Silmaril.Machine.PageData

/-! ## Re-exports: `Page.Equiv` and Setoid

The proofs module uses the name `Equiv` (without leading `Page.`) inside
`namespace Silmaril.Proofs.Machine.Page` to avoid a duplicate-namespace warning.
Here, still inside `namespace Silmaril.Machine.Page`, we again use the unqualified
name `Equiv` — users open `Silmaril.Machine.Page` and refer to it as `Page.Equiv`.
-/

/-- Read-pointwise semantic equality on `Page h`.
`Page.Equiv p q` holds iff `p` and `q` return the same byte at every index. -/
def Equiv {h : Nat} (p q : Page h) : Prop :=
  Silmaril.Proofs.Machine.Page.Equiv p q

theorem Equiv.refl {h : Nat} (p : Page h) : Equiv p p :=
  Silmaril.Proofs.Machine.Page.Equiv.refl p

theorem Equiv.symm {h : Nat} {p q : Page h} : Equiv p q → Equiv q p :=
  Silmaril.Proofs.Machine.Page.Equiv.symm

theorem Equiv.trans {h : Nat} {p q r : Page h} :
    Equiv p q → Equiv q r → Equiv p r :=
  Silmaril.Proofs.Machine.Page.Equiv.trans

/-- Named Setoid on `Page h` by read-pointwise equality.
Not a global `@[instance]`. -/
def pageSetoid (h : Nat) : Setoid (Page h) :=
  Silmaril.Proofs.Machine.Page.pageSetoid h

/-! ## Re-export: `PageQ` -/

/-- Quotient of `Page h` by read-pointwise equivalence. -/
def PageQ (h : Nat) : Type :=
  Silmaril.Proofs.Machine.Page.PageQ h

/-! ## Re-exports: `Page.toPageVal` and `PageVal.toPage` -/

/-- Convert a compressed page to its denotational byte function. -/
def toPageVal {h : Nat} (p : Page h) : PageVal (2^h) :=
  Silmaril.Proofs.Machine.Page.toPageVal p

/-- Constructive compressing encoder from a byte function to a `Page h`.
Builds the tree via `mkBranch`, collapsing equal uniforms. -/
def PageVal.toPage {h : Nat} (f : PageVal (2^h)) : Page h :=
  Silmaril.Proofs.Machine.Page.PageVal.toPage f

/-- `toPageVal ∘ toPage = id`: reading after encoding recovers the function. -/
theorem toPageVal_toPage {h : Nat} (f : PageVal (2^h)) :
    toPageVal (PageVal.toPage f) = f :=
  Silmaril.Proofs.Machine.Page.toPageVal_toPage f

/-- Round-trip up to `Page.Equiv`: encoding then reading is semantically the identity. -/
theorem toPage_toPageVal_equiv {h : Nat} (p : Page h) :
    Equiv p (PageVal.toPage (toPageVal p)) :=
  Silmaril.Proofs.Machine.Page.toPage_toPageVal_equiv p

/-! ## Re-export: update congruence -/

/-- `updateFin` respects `Page.Equiv`.  Well-definedness witness for `PageLike.set` on `PageQ`. -/
theorem updateFin_congr {h : Nat} {p q : Page h} (i : Fin (2^h)) (b : UInt8)
    (heq : Equiv p q) : Equiv (p.updateFin i b) (q.updateFin i b) :=
  Silmaril.Proofs.Machine.Page.updateFin_congr i b heq

/-! ## Re-export: `PageQ h ≃ PageVal (2^h)` -/

/-- Checked `Lean Equiv` between `PageQ h` and `PageVal (2^h)`.

```
pageQEquivPageVal h : PageQ h ≃ PageVal (2^h)
```

Forward: lift `Page.toPageVal` over the quotient (well-defined by `funext heq`).
Backward: `Quotient.mk ∘ PageVal.toPage`.
Both inverses proved without `sorry`. -/
def pageQEquivPageVal (h : Nat) : PageQ h ≃ PageVal (2^h) :=
  Silmaril.Proofs.Machine.Page.pageQEquivPageVal h

end Silmaril.Machine.Page
