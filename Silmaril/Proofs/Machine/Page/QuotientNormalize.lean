module

public import Silmaril.Machine.Page.Quotient
public import Silmaril.Machine.Page.Normalize

/-! # Bridge proofs: `Page.Equiv` ↔ `normalize` and `PageQ h ≃ CanonicalPage h`

Implementation module.  Public API is re-exported by
`Silmaril.Machine.Page.QuotientNormalize`.

## Contents

* `equiv_iff_normalize_eq` — `Page.Equiv p q ↔ normalize p = normalize q`.
* `pageQEquivCanonical`    — `PageQ h ≃ CanonicalPage h`.

The first theorem is proved by threading through `normalize_eq_iff_reads` and
unfolding the `Fin`-indexed `readFin` to the `Nat`-indexed `read`.

The second is built from `Quotient.lift`/`Quotient.ind`/`Quotient.sound`, following
the same construction as `pageQEquivPageVal` in `Silmaril.Proofs.Machine.Page.Quotient`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.Page.Bridge

open Silmaril.Machine.Page
open Silmaril.Machine (CanonicalPage)

/-- `Page.Equiv p q` holds iff `normalize p = normalize q`.

Two compressed pages are semantically equal (read identically at every index) iff
they have the same canonical representative under `normalize`. -/
theorem equiv_iff_normalize_eq {h : Nat} (p q : Page h) :
    Equiv p q ↔ normalize p = normalize q := by
  rw [normalize_eq_iff_reads]
  constructor
  · intro heq i hi
    have hmatch := heq ⟨i, hi⟩
    simp only [Page.readFin] at hmatch
    exact hmatch
  · intro heq i
    show p.read i.val = q.read i.val
    exact heq i.val i.isLt

/-- `PageQ h ≃ CanonicalPage h`: the quotient of compressed pages by semantic equality
is equivalent to the subtype of canonically-normal pages.

Forward: `Quotient.lift CanonicalPage.fromRaw`, well-defined because `Equiv`-related
pages have the same `normalize` (by `equiv_iff_normalize_eq`).

Backward: embed a canonical page as a quotient class via `Quotient.mk`.

Left inverse: `⟦normalize p⟧ = ⟦p⟧` holds by `Equiv (normalize p) p`, which follows
from `normalize (normalize p) = normalize p` (idempotency of `normalize`).

Right inverse: `normalize cp.val = cp.val` holds because `cp` is already normal
(`normalize_id_of_normal cp.property`). -/
def pageQEquivCanonical (h : Nat) : PageQ h ≃ CanonicalPage h where
  toFun :=
    Quotient.lift CanonicalPage.fromRaw (fun p q heq =>
      Subtype.ext ((equiv_iff_normalize_eq p q).mp heq))
  invFun cp :=
    Quotient.mk (pageSetoid h) cp.val
  left_inv := Quotient.ind (fun p =>
    Quotient.sound ((equiv_iff_normalize_eq (normalize p) p).mpr
      (normalize_normalize p)))
  right_inv cp :=
    Subtype.ext (normalize_id_of_normal cp.property)

end Silmaril.Proofs.Machine.Page.Bridge
