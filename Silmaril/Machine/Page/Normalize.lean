module

public import Silmaril.Machine.Page.Thms
public import Silmaril.Proofs.Machine.Page.Normalize

/-! # Compressed kernel pages: normalization and canonical form

Public interface for page normalization.  Definitions live in
`Silmaril.Proofs.Machine.Page.Normalize`; this header re-exports them and
adds the `CanonicalPage` subtype.

## Normal form predicate (`Normal`)

`Normal p` holds when `p` has no `branch` node whose two children are
the same `uniform` value.  This is exactly the invariant maintained by
`mkBranch`: calling `mkBranch` never introduces an equal-uniform pair.

## Normalization function (`normalize`)

`normalize p` rebuilds `p` bottom-up using `mkBranch`, collapsing any
equal-uniform siblings.  Uniform leaves are returned directly (no allocation).
The result always satisfies `Normal`.

## CanonicalPage subtype

`CanonicalPage h` is `{ p : Page h // Normal p }`.  Its interface:

* `CanonicalPage.normalize` / `fromRaw` — certified normalization.
* `CanonicalPage.read` — read a byte (identical to the underlying `Page.read`).
* `CanonicalPage.update` — path-local update via `Page.update`, which uses
  `mkBranch` throughout and therefore preserves `Normal` without a full
  re-normalization pass on each write.

## Theorems

| Name | Statement |
|------|-----------|
| `normalize_read_eq`         | `(normalize p).read i = p.read i` |
| `normalize_is_normal`       | `Normal (normalize p)` |
| `normalize_id_of_normal`    | `Normal p → normalize p = p` |
| `normalize_normalize`       | `normalize (normalize p) = normalize p` |
| `uniform_ne_branch_of_normal` | a `Normal` branch cannot read as a uniform |
| `normal_ext`                | two `Normal` pages with identical reads are equal |
| `normalize_eq_iff_reads`    | `normalize p = normalize q ↔ ∀ i < 2^h, p.read i = q.read i` |
| `update_preserves_normal`   | `Normal p → Normal (p.update i v)` |
| `CanonicalPage.read_update_eq` | `(cp.update i v).read i = v` |
| `CanonicalPage.read_update_ne` | `i ≠ j → (cp.update i v).read j = cp.read j` |
-/

@[expose] public section

namespace Silmaril.Machine.Page

-- In this module system, `open` on a plain-imported namespace does not bring
-- names into scope; use abbrev aliases and fully-qualified proof terms instead.
-- See: `Silmaril.Machine.Abi.CrossAbi.Thms` for the established pattern.

/-- `Normal p` holds when every branch node has children that are not both the
same uniform value.  Alias for `Silmaril.Proofs.Machine.Page.Normal`. -/
abbrev Normal {h : Nat} (p : Page h) : Prop := Silmaril.Proofs.Machine.Page.Normal p

/-- `normalize p` rebuilds `p` bottom-up using `mkBranch`, collapsing
equal-uniform siblings.  Alias for `Silmaril.Proofs.Machine.Page.normalize`. -/
abbrev normalize {h : Nat} (p : Page h) : Page h :=
  Silmaril.Proofs.Machine.Page.normalize p

/-! ### Normal predicate: basic constructors / projections -/

/-- A uniform page satisfies `Normal`. -/
theorem normal_uniform {h : Nat} (b : UInt8) : Normal (Page.uniform b : Page h) :=
  .uniform b

/-- A branch with normal, non-same-uniform children satisfies `Normal`. -/
theorem normal_branch {h : Nat} {l r : Page h}
    (hl : Normal l) (hr : Normal r)
    (hne : ¬ ∃ b : UInt8, l = Page.uniform b ∧ r = Page.uniform b) :
    Normal (Page.branch l r) :=
  .branch hl hr hne

/-- `mkBranch` preserves `Normal`. -/
theorem mkBranch_preserves_normal {h : Nat} {l r : Page h}
    (hl : Normal l) (hr : Normal r) : Normal (Page.mkBranch l r) :=
  Silmaril.Proofs.Machine.Page.mkBranch_normal hl hr

/-! ### Semantic preservation -/

/-- `normalize` does not change any byte. -/
theorem normalize_read_eq {h : Nat} (p : Page h) (i : Nat) :
    (normalize p).read i = p.read i :=
  Silmaril.Proofs.Machine.Page.normalize_read p i

/-! ### Normal form -/

/-- The result of `normalize` is always normal. -/
theorem normalize_is_normal {h : Nat} (p : Page h) : Normal (normalize p) :=
  Silmaril.Proofs.Machine.Page.normalize_normal p

/-- `normalize` is the identity on pages that are already normal. -/
theorem normalize_id_of_normal {h : Nat} {p : Page h} (hn : Normal p) :
    normalize p = p :=
  Silmaril.Proofs.Machine.Page.normalize_fixes_normal hn

/-- `normalize` is idempotent. -/
theorem normalize_normalize {h : Nat} (p : Page h) :
    normalize (normalize p) = normalize p :=
  Silmaril.Proofs.Machine.Page.normalize_idem p

/-! ### Uniqueness / extensionality -/

/-- A `Normal` branch page cannot read identically to a uniform page. -/
theorem uniform_ne_branch_of_normal {h : Nat} {l r : Page h}
    (hn : Normal (Page.branch l r)) (b : UInt8)
    (hreads : ∀ i, i < 2 ^ (h + 1) → (Page.branch l r).read i = b) : False :=
  Silmaril.Proofs.Machine.Page.uniform_ne_branch hn b hreads

/-- Two normal pages with identical reads are structurally equal. -/
theorem normal_ext {h : Nat} {p q : Page h}
    (hp : Normal p) (hq : Normal q)
    (hreads : ∀ i, i < 2 ^ h → p.read i = q.read i) : p = q :=
  Silmaril.Proofs.Machine.Page.normal_uniq p q hp hq hreads

/-- `normalize p = normalize q` iff `p` and `q` agree on every
in-bounds read.  Raw structural equality and semantic equality coincide on
canonical representatives. -/
theorem normalize_eq_iff_reads {h : Nat} (p q : Page h) :
    normalize p = normalize q ↔
    ∀ i, i < 2 ^ h → p.read i = q.read i :=
  Silmaril.Proofs.Machine.Page.normalize_eq_iff p q

/-! ### update preserves Normal -/

/-- `Page.update` preserves normality: since `update` uses `mkBranch` on each
path node, the result is normal whenever the input is. -/
theorem update_preserves_normal {h : Nat} {p : Page h} (hn : Normal p)
    (i : Nat) (v : UInt8) : Normal (p.update i v) :=
  Silmaril.Proofs.Machine.Page.update_normal hn i v

/-! ### Public qualified alias -/

set_option linter.dupNamespace false in
/-- Public qualified alias: `Page.normalize p` rebuilds `p` bottom-up using
`mkBranch`, collapsing equal-uniform siblings.  Dot-notation `p.normalize`
also works.  Equivalent to `Silmaril.Proofs.Machine.Page.normalize`. -/
abbrev Page.normalize {h : Nat} (p : Page h) : Page h :=
  Silmaril.Proofs.Machine.Page.normalize p

end Silmaril.Machine.Page

/-! ### CanonicalPage subtype -/

namespace Silmaril.Machine

open Silmaril.Machine.Page
-- Normal and normalize are available via open Silmaril.Machine.Page (the abbrev aliases above)

/-- `CanonicalPage h` is a `Page h` together with a proof that it satisfies
`Normal`.  Operations on `CanonicalPage` preserve the normality certificate. -/
def CanonicalPage (h : Nat) : Type := { p : Page h // Normal p }

namespace CanonicalPage

/-- Normalize any raw page, returning a certified canonical page. -/
def fromRaw {h : Nat} (p : Page h) : CanonicalPage h :=
  ⟨normalize p, normalize_is_normal p⟩

/-- Alias: `normalize` as a function from raw pages to `CanonicalPage`. -/
abbrev normalize {h : Nat} (p : Page h) : CanonicalPage h := fromRaw p

/-- Read a byte from a canonical page (same as the underlying raw `Page.read`). -/
def read {h : Nat} (cp : CanonicalPage h) (i : Nat) : UInt8 := cp.val.read i

/-- Path-local update: delegate to `Page.update`, which uses `mkBranch`
throughout and therefore preserves normality without global re-normalization. -/
def update {h : Nat} (cp : CanonicalPage h) (i : Nat) (v : UInt8) : CanonicalPage h :=
  ⟨cp.val.update i v, update_preserves_normal cp.property i v⟩

/-- `read` after `fromRaw` agrees with the original page's read. -/
theorem fromRaw_read {h : Nat} (p : Page h) (i : Nat) :
    (fromRaw p).read i = p.read i :=
  normalize_read_eq p i

/-- Read-after-write at the updated index returns the written value. -/
theorem read_update_eq {h : Nat} (cp : CanonicalPage h) (i : Nat)
    (hi : i < 2 ^ h) (v : UInt8) :
    (cp.update i v).read i = v :=
  Silmaril.Machine.Page.read_update_eq cp.val i hi v

/-- Read-after-write at a different in-bounds index is unchanged. -/
theorem read_update_ne {h : Nat} (cp : CanonicalPage h) (i j : Nat)
    (hi : i < 2 ^ h) (hj : j < 2 ^ h) (hij : i ≠ j) (v : UInt8) :
    (cp.update i v).read j = cp.read j :=
  Silmaril.Machine.Page.read_update_ne cp.val i j hi hj hij v

/-- `fromRaw` of an already-normal page wraps it without change. -/
theorem fromRaw_val_of_normal {h : Nat} {p : Page h} (hn : Normal p) :
    (fromRaw p).val = p := normalize_id_of_normal hn

/-- Two canonical pages are equal iff they agree on every in-bounds read. -/
theorem ext_iff {h : Nat} (cp cq : CanonicalPage h) :
    cp = cq ↔ ∀ i, i < 2 ^ h → cp.read i = cq.read i := by
  constructor
  · intro heq i _; subst heq; rfl
  · intro hreads
    apply Subtype.ext
    exact normal_ext cp.property cq.property hreads

end CanonicalPage

end Silmaril.Machine
