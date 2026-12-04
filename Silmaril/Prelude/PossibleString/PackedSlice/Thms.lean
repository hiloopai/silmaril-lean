module

public import Silmaril.Prelude.PossibleString.PackedSlice.Defs
public import Silmaril.Prelude.PossibleString.Window.Defs
public import Silmaril.Prelude.PossibleString.Agreement.Defs
import Silmaril.Proofs.Prelude.PossibleString.PackedSlice

/-! # Laws of packed slice reads

* Per-byte access: `agrees_iff`, and `agrees_iff_observes` (a `Window.Observes`).
* One-byte reads reconstruct a cell: `mem_iff_read_one`.
* Zero length reads exactly the zero-width value: `read_zero`.
* A hole leaves no read: `read_eq_empty_iff`. Subsingleton cells give at most one read:
  `read_subsingleton`.
* Containment: a value agreeing on a span gives, by `sub`, a value agreeing on any contained
  span (`agrees_sub_of_within`). The converse fails: a hole outside the smaller span empties
  only the larger read.
* Adjacency: `agrees_join_iff`, and the product law `mem_read_append_iff`.
* Comparison over all contained spans: inclusion is `SubOn` (`read_subset_iff`) and equality
  is `AgreeOn` (`read_eq_iff`) on the span's `Range`. -/

@[expose] public section

namespace Silmaril.PossibleString.PackedSlice

theorem agrees_iff (p : BytePoint) (s : Span.Absolute) (v : PackedNat (8 * s.length)) :
    Agrees p s v ↔ ∀ i < s.length, v.getByte i ∈ p (s.start + i) :=
  Proofs.Prelude.PossibleString.PackedSlice.agrees_iff p s v

theorem agrees_iff_observes (p : BytePoint) (s : Span.Absolute) (v : PackedNat (8 * s.length)) :
    Agrees p s v ↔ Observes p ⟨s.start, s.length, fun j => {v.getByte j}⟩ :=
  Proofs.Prelude.PossibleString.PackedSlice.agrees_iff_observes p s v

theorem mem_iff_read_one (p : BytePoint) (a : Nat) (b : UInt8) :
    b ∈ p a ↔ ∃ v ∈ read p ⟨a, 1⟩, v.getByte 0 = b :=
  Proofs.Prelude.PossibleString.PackedSlice.mem_iff_read_one p a b

theorem read_zero (p : BytePoint) (a : Nat) : read p ⟨a, 0⟩ = {0} :=
  Proofs.Prelude.PossibleString.PackedSlice.read_zero p a

theorem read_eq_empty_iff (p : BytePoint) (s : Span.Absolute) :
    read p s = ∅ ↔ ∃ i < s.length, p (s.start + i) = ∅ :=
  Proofs.Prelude.PossibleString.PackedSlice.read_eq_empty_iff p s

theorem read_subsingleton {p : BytePoint} {s : Span.Absolute}
    (h : ∀ i < s.length, (p (s.start + i)).Subsingleton) : (read p s).Subsingleton :=
  Proofs.Prelude.PossibleString.PackedSlice.read_subsingleton h

theorem getByte_sub {bits : Nat} (v : PackedNat bits) {off len i : Nat} (hi : i < len)
    (hfit : off + len ≤ bits / 8) : (sub v off len).getByte i = v.getByte (off + i) :=
  Proofs.Prelude.PossibleString.PackedSlice.getByte_sub v hi hfit

/-- A value agreeing on a span gives a value agreeing on every contained span. -/
theorem agrees_sub_of_within {p : BytePoint} {s t : Span.Absolute} {v : PackedNat (8 * s.length)}
    (h : Agrees p s v) (ht : t.Within s) : Agrees p t (sub v (t.start - s.start) t.length) :=
  Proofs.Prelude.PossibleString.PackedSlice.agrees_sub_of_within h ht

theorem getByte_join {n k : Nat} (a : PackedNat (8 * n)) (b : PackedNat (8 * k)) (i : Nat) :
    (join a b).getByte i = if i < n then a.getByte i else b.getByte (i - n) :=
  Proofs.Prelude.PossibleString.PackedSlice.getByte_join a b i

theorem agrees_join_iff {p : BytePoint} {a n k : Nat} (v₁ : PackedNat (8 * n))
    (v₂ : PackedNat (8 * k)) :
    Agrees p ⟨a, n + k⟩ (join v₁ v₂) ↔ Agrees p ⟨a, n⟩ v₁ ∧ Agrees p ⟨a + n, k⟩ v₂ :=
  Proofs.Prelude.PossibleString.PackedSlice.agrees_join_iff v₁ v₂

theorem join_sub {n k : Nat} (v : PackedNat (8 * (n + k))) : join (sub v 0 n) (sub v n k) = v :=
  Proofs.Prelude.PossibleString.PackedSlice.join_sub v

/-- Reads of a joined span are exactly joins of independent reads of its two pieces. -/
theorem mem_read_append_iff {p : BytePoint} {a n k : Nat} (v : PackedNat (8 * (n + k))) :
    v ∈ read p ⟨a, n + k⟩ ↔
      ∃ v₁ ∈ read p ⟨a, n⟩, ∃ v₂ ∈ read p ⟨a + n, k⟩, join v₁ v₂ = v :=
  Proofs.Prelude.PossibleString.PackedSlice.mem_read_append_iff v

theorem read_subset_iff {p q : BytePoint} {s : Span.Absolute} :
    (∀ t : Span.Absolute, t.Within s → read p t ⊆ read q t) ↔
      SubOn (Range s.start s.stop) p q :=
  Proofs.Prelude.PossibleString.PackedSlice.read_subset_iff

theorem read_eq_iff {p q : BytePoint} {s : Span.Absolute} :
    (∀ t : Span.Absolute, t.Within s → read p t = read q t) ↔
      AgreeOn (Range s.start s.stop) p q :=
  Proofs.Prelude.PossibleString.PackedSlice.read_eq_iff

end Silmaril.PossibleString.PackedSlice
