module

public import Silmaril.Machine.GPage.Normalize.Defs
import Silmaril.Proofs.Machine.GPage.Normalize.Basic

/-! # Generic normalisation: theorem header

Public theorems for `GPage.normalize [DecidableEq α]`.

## Read / normalization

* `read_normalize` — `(normalize p).read i = p.read i` (read coherence).
* `normalize_idempotent` — `normalize (normalize p) = normalize p`.
* `normalize_uniform_iff` — `normalize p = uniform a ↔ ∀ i < 2^h, p.read i = a`.

## Extensional quotient

* `normalize_ext` — equal reads → equal normalizations (backward).
* `normalize_eq_imp_reads_eq` — equal normalizations → equal reads (forward).
* `normalize_eq_iff_reads_eq` — the full biconditional.

## Relationship to `mkBranch`

`mkBranch [BEq α]` is the update-time smart constructor that collapses
equal uniform halves using `BEq`. After `[LawfulBEq α]`, updates via
`updateFin` already keep the write path normalised; `normalize` additionally
compresses siblings that were left expanded. Both produce a compressed tree,
but `normalize` provides a canonical extensional representative.

## Space and time

* `normalize` traverses every node: O(nodeCount p) time.
* The result has at most O(2^h) nodes (fully expanded), but typically fewer.
* After `normalize`, the tree is in normal form (`normalize_idempotent`).
-/

@[expose] public section

namespace Silmaril.Machine.GPage

universe u

variable {α : Type u}

open Silmaril.Proofs.Machine.GPage.Normalize

/-! ### Read coherence -/

/-- Normalisation preserves reads: `(normalize p).read i = p.read i`. -/
theorem normalize_read_coherence [DecidableEq α] {h : Nat} (p : GPage α h) (i : Nat) :
    (GPage.normalize p).read i = p.read i :=
  read_normalize p i

/-! ### Idempotence -/

/-- Normalising twice gives the same result as normalising once. -/
theorem normalize_idempotent [DecidableEq α] {h : Nat} (p : GPage α h) :
    GPage.normalize (GPage.normalize p) = GPage.normalize p :=
  Silmaril.Proofs.Machine.GPage.Normalize.normalize_idempotent p

/-! ### Uniform iff -/

/-- `normalize p = uniform a` iff every slot reads `a`. -/
theorem normalize_uniform_iff [DecidableEq α] {h : Nat} (p : GPage α h) (a : α) :
    GPage.normalize p = .uniform a ↔ ∀ i, i < 2 ^ h → p.read i = a :=
  Silmaril.Proofs.Machine.GPage.Normalize.normalize_uniform_iff p a

/-! ### Extensional quotient -/

/-- Equal reads imply equal normalizations. -/
theorem normalize_ext [DecidableEq α] {h : Nat} (p q : GPage α h)
    (h : ∀ i, i < 2 ^ h → p.read i = q.read i) :
    GPage.normalize p = GPage.normalize q :=
  Silmaril.Proofs.Machine.GPage.Normalize.normalize_ext p q h

/-- Equal normalizations imply equal reads. -/
theorem normalize_eq_imp_reads_eq [DecidableEq α] {h : Nat} (p q : GPage α h)
    (i : Nat) (hi : i < 2 ^ h) (heq : GPage.normalize p = GPage.normalize q) :
    p.read i = q.read i :=
  Silmaril.Proofs.Machine.GPage.Normalize.normalize_eq_imp_reads_eq p q i hi heq

/-- Full extensional quotient: `normalize p = normalize q ↔ ∀ i < 2^h, p.read i = q.read i`. -/
theorem normalize_eq_iff_reads_eq [DecidableEq α] {h : Nat} (p q : GPage α h) :
    GPage.normalize p = GPage.normalize q ↔ ∀ i, i < 2 ^ h → p.read i = q.read i :=
  Silmaril.Proofs.Machine.GPage.Normalize.normalize_eq_iff_reads_eq p q

end Silmaril.Machine.GPage
