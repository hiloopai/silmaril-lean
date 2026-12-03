module

public import Silmaril.Prelude.PossibleString.Runs.Defs
public import Silmaril.Prelude.PossibleString.Interval.Thms
import Silmaril.Proofs.Prelude.PossibleString.Runs

/-!
# Maximal runs: theorems

* Membership: `covers_cons`, `covers_append`, `mem_toSet`, `mem_toFinset`.
* Canonical lists: `canonical_cons_iff` gives a recursive characterization by membership.
  `canonical_pairwise` gives strict gaps between any two runs. `canonical_append_iff` is the
  law for concatenating separated families.
* Uniqueness: `eq_of_covers_iff`. Canonical run lists covering the same points are equal.
* Finite supports: `canonical_ofFinset`, `covers_ofFinset` and `eq_ofFinset_iff`. `ofFinset s`
  is the unique canonical run list covering `s`.
* Families: `normalize` is canonical, covers the same points as its input (`covers_normalize`),
  fixes canonical lists, and depends only on the covered points (`normalize_eq_normalize_iff`).
  Adjacent members may be joined first (`normalize_append_adjacent`).

Longer proofs are in `Silmaril.Proofs.Prelude.PossibleString.Runs`.
-/

public section

namespace Silmaril.PossibleString.Runs

/-! ## Membership -/

@[simp] theorem covers_nil (x : Nat) : ¬ Covers [] x :=
  Proofs.Prelude.PossibleString.Runs.covers_nil x

@[simp] theorem covers_cons {r : Interval} {rs : List Interval} {x : Nat} :
    Covers (r :: rs) x ↔ x ∈ r ∨ Covers rs x :=
  Proofs.Prelude.PossibleString.Runs.covers_cons

@[simp] theorem covers_append {rs ss : List Interval} {x : Nat} :
    Covers (rs ++ ss) x ↔ Covers rs x ∨ Covers ss x :=
  Proofs.Prelude.PossibleString.Runs.covers_append

@[simp] theorem mem_toSet {runs : List Interval} {x : Nat} : x ∈ toSet runs ↔ Covers runs x :=
  Iff.rfl

@[simp] theorem mem_toFinset {runs : List Interval} {x : Nat} :
    x ∈ toFinset runs ↔ Covers runs x :=
  Proofs.Prelude.PossibleString.Runs.mem_toFinset

@[simp] theorem coe_toFinset (runs : List Interval) : (toFinset runs : Set Nat) = toSet runs :=
  Set.ext fun _ => mem_toFinset

/-! ## Canonical run lists -/

@[simp] theorem canonical_nil : Canonical [] := trivial

theorem canonical_cons_iff {r : Interval} {rs : List Interval} :
    Canonical (r :: rs) ↔ r.Nonempty ∧ Canonical rs ∧ ∀ x, Covers rs x → r.hi < x :=
  Proofs.Prelude.PossibleString.Runs.canonical_cons_iff

theorem Canonical.nonempty {runs : List Interval} (h : Canonical runs) {r : Interval}
    (hr : r ∈ runs) : r.Nonempty :=
  Proofs.Prelude.PossibleString.Runs.nonempty_of_mem h hr

/-- Any two runs of a canonical list, in list order, have a strict gap between them. -/
theorem Canonical.pairwise {runs : List Interval} (h : Canonical runs) :
    runs.Pairwise (fun a b => a.hi < b.lo) :=
  Proofs.Prelude.PossibleString.Runs.canonical_pairwise h

/-- The first run starts at the least covered point. -/
theorem Canonical.lo_le {r : Interval} {rs : List Interval} (h : Canonical (r :: rs))
    {x : Nat} (hx : Covers (r :: rs) x) : r.lo ≤ x :=
  Proofs.Prelude.PossibleString.Runs.lo_le_of_covers h hx

/-- Separated families concatenate: `rs ++ ss` is canonical exactly when both parts are and
every point of `rs` lies at least two below every point of `ss`. -/
theorem canonical_append_iff {rs ss : List Interval} :
    Canonical (rs ++ ss) ↔
      Canonical rs ∧ Canonical ss ∧ ∀ x y, Covers rs x → Covers ss y → x + 1 < y :=
  Proofs.Prelude.PossibleString.Runs.canonical_append_iff

/-- **Uniqueness.** Canonical run lists covering the same points are equal. -/
theorem eq_of_covers_iff {rs ss : List Interval} (hrs : Canonical rs) (hss : Canonical ss)
    (h : ∀ x, Covers rs x ↔ Covers ss x) : rs = ss :=
  Proofs.Prelude.PossibleString.Runs.eq_of_covers_iff hrs hss h

/-! ## Maximal runs of a finite set -/

theorem canonical_ofFinset (s : Finset Nat) : Canonical (ofFinset s) :=
  Proofs.Prelude.PossibleString.Runs.canonical_ofFinset s

@[simp] theorem covers_ofFinset {s : Finset Nat} {x : Nat} : Covers (ofFinset s) x ↔ x ∈ s :=
  Proofs.Prelude.PossibleString.Runs.covers_ofFinset

/-- `ofFinset s` is the only canonical run list covering exactly `s`. -/
theorem eq_ofFinset_iff {runs : List Interval} {s : Finset Nat} (h : Canonical runs) :
    runs = ofFinset s ↔ ∀ x, Covers runs x ↔ x ∈ s :=
  ⟨fun e _ => e ▸ covers_ofFinset,
    fun hc => eq_of_covers_iff h (canonical_ofFinset s) fun x => (hc x).trans covers_ofFinset.symm⟩

@[simp] theorem toFinset_ofFinset (s : Finset Nat) : toFinset (ofFinset s) = s :=
  Finset.ext fun _ => mem_toFinset.trans covers_ofFinset

theorem ofFinset_toFinset {runs : List Interval} (h : Canonical runs) :
    ofFinset (toFinset runs) = runs :=
  ((eq_ofFinset_iff h).mpr fun _ => mem_toFinset.symm).symm

@[simp] theorem ofFinset_empty : ofFinset ∅ = [] :=
  ((eq_ofFinset_iff canonical_nil).mpr fun x => by simp).symm

/-! ## Normalizing families of intervals -/

@[simp] theorem covers_add {i : Interval} {runs : List Interval} {x : Nat} :
    Covers (add i runs) x ↔ x ∈ i ∨ Covers runs x :=
  Proofs.Prelude.PossibleString.Runs.covers_add

theorem Canonical.add {runs : List Interval} (h : Canonical runs) (i : Interval) :
    Canonical (add i runs) :=
  Proofs.Prelude.PossibleString.Runs.canonical_add h

theorem canonical_normalize (family : List Interval) : Canonical (normalize family) :=
  (Proofs.Prelude.PossibleString.Runs.normalize_spec family).1

@[simp] theorem covers_normalize {family : List Interval} {x : Nat} :
    Covers (normalize family) x ↔ Covers family x :=
  (Proofs.Prelude.PossibleString.Runs.normalize_spec family).2 x

theorem normalize_eq_self {runs : List Interval} (h : Canonical runs) : normalize runs = runs :=
  eq_of_covers_iff (canonical_normalize runs) h fun _ => covers_normalize

/-- Normalizing a family yields the maximal runs of the points it covers. -/
theorem normalize_eq_ofFinset (family : List Interval) :
    normalize family = ofFinset (toFinset family) :=
  (eq_ofFinset_iff (canonical_normalize family)).mpr fun _ =>
    covers_normalize.trans mem_toFinset.symm

/-- Two families normalize to the same runs exactly when they cover the same points. -/
theorem normalize_eq_normalize_iff {family family' : List Interval} :
    normalize family = normalize family' ↔ ∀ x, Covers family x ↔ Covers family' x :=
  Proofs.Prelude.PossibleString.Runs.normalize_eq_normalize_iff

/-- Joining two adjacent, non-reversed members of a family does not change the covered points. -/
theorem covers_append_adjacent {rs ss : List Interval} {a b : Interval} (ha : a.lo ≤ a.hi)
    (hb : b.lo ≤ b.hi) (hab : a.hi = b.lo) {x : Nat} :
    Covers (rs ++ a :: b :: ss) x ↔ Covers (rs ++ ⟨a.lo, b.hi⟩ :: ss) x :=
  Proofs.Prelude.PossibleString.Runs.covers_append_adjacent ha hb hab

/-- Joining two adjacent, non-reversed members of a family does not change its normalization. -/
theorem normalize_append_adjacent {rs ss : List Interval} {a b : Interval} (ha : a.lo ≤ a.hi)
    (hb : b.lo ≤ b.hi) (hab : a.hi = b.lo) :
    normalize (rs ++ a :: b :: ss) = normalize (rs ++ ⟨a.lo, b.hi⟩ :: ss) :=
  normalize_eq_normalize_iff.mpr fun _ => covers_append_adjacent ha hb hab

end Silmaril.PossibleString.Runs
