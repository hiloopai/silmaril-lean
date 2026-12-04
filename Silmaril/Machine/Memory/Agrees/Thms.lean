module

public import Silmaril.Machine.Memory.Agrees.Defs
public import Silmaril.Prelude.PossibleString.PackedSlice.Thms
import Silmaril.Proofs.Machine.Memory.Agrees

/-! # Laws of packed memory reads

* `agrees_iff`: agreement is the stored byte at every offset.
* `readPacked?_eq_some_iff` and `readPacked?_eq_none_iff`: the executable read returns `some v`
  exactly when `v` agrees, and `none` exactly when the slice read is empty, that is when the
  span has a hole (`readPacked?_eq_none_iff_hole`).
* Single byte, zero length, containment, adjacency (`readPacked?_one`, `readPacked?_zero`,
  `readPacked?_of_within`, `readPacked?_join_iff`).
* Comparison over all contained spans (`readPacked?_subset_iff`, `readPacked?_eq_iff`): read
  inclusion is "every defined byte stays the same", read equality is equality of `readByte?`. -/

@[expose] public section

namespace Silmaril.Machine.Memory

open Silmaril.PossibleString

theorem agrees_iff (m : Memory) (s : Span.Absolute) (v : PackedNat (8 * s.length)) :
    m.toExtension.Agrees s v ↔ ∀ i < s.length, m.readByte? (s.start + i) = some (v.getByte i) :=
  Proofs.Machine.Memory.Agrees.agrees_iff m s v

theorem readBytes?_eq_some_iff (m : Memory) (a n : Nat) (bs : List UInt8) :
    m.readBytes? a n = some bs ↔ bs.length = n ∧ ∀ i < n, m.readByte? (a + i) = bs[i]? :=
  Proofs.Machine.Memory.Agrees.readBytes?_eq_some_iff m a n bs

theorem readPacked?_eq_some_iff (m : Memory) (s : Span.Absolute) (v : PackedNat (8 * s.length)) :
    m.readPacked? s = some v ↔ m.toExtension.Agrees s v :=
  Proofs.Machine.Memory.Agrees.readPacked?_eq_some_iff m s v

theorem readPacked?_eq_none_iff (m : Memory) (s : Span.Absolute) :
    m.readPacked? s = none ↔ PackedSlice.read m.point s = ∅ :=
  Proofs.Machine.Memory.Agrees.readPacked?_eq_none_iff m s

theorem readPacked?_eq_none_iff_hole (m : Memory) (s : Span.Absolute) :
    m.readPacked? s = none ↔ ∃ i < s.length, m.readByte? (s.start + i) = none :=
  Proofs.Machine.Memory.Agrees.readPacked?_eq_none_iff_hole m s

theorem readPacked?_one (m : Memory) (a : Nat) :
    (m.readPacked? ⟨a, 1⟩).map (·.getByte 0) = m.readByte? a :=
  Proofs.Machine.Memory.Agrees.readPacked?_one m a

theorem readPacked?_zero (m : Memory) (a : Nat) : m.readPacked? ⟨a, 0⟩ = some 0 :=
  Proofs.Machine.Memory.Agrees.readPacked?_zero m a

/-- A successful read of a span gives the read of every contained span. A failed read says
nothing about contained spans. -/
theorem readPacked?_of_within {m : Memory} {s t : Span.Absolute} {v : PackedNat (8 * s.length)}
    (h : m.readPacked? s = some v) (ht : t.Within s) :
    m.readPacked? t = some (PackedSlice.sub v (t.start - s.start) t.length) :=
  Proofs.Machine.Memory.Agrees.readPacked?_of_within h ht

theorem readPacked?_join_iff {m : Memory} {a n k : Nat} (v₁ : PackedNat (8 * n))
    (v₂ : PackedNat (8 * k)) :
    m.readPacked? ⟨a, n + k⟩ = some (PackedSlice.join v₁ v₂) ↔
      m.readPacked? ⟨a, n⟩ = some v₁ ∧ m.readPacked? ⟨a + n, k⟩ = some v₂ :=
  Proofs.Machine.Memory.Agrees.readPacked?_join_iff v₁ v₂

theorem readPacked?_subset_iff {m m' : Memory} {s : Span.Absolute} :
    (∀ t : Span.Absolute, t.Within s → ∀ v, m.readPacked? t = some v → m'.readPacked? t = some v) ↔
      ∀ i < s.length, ∀ b, m.readByte? (s.start + i) = some b →
        m'.readByte? (s.start + i) = some b :=
  Proofs.Machine.Memory.Agrees.readPacked?_subset_iff

theorem readPacked?_eq_iff {m m' : Memory} {s : Span.Absolute} :
    (∀ t : Span.Absolute, t.Within s → m.readPacked? t = m'.readPacked? t) ↔
      ∀ i < s.length, m.readByte? (s.start + i) = m'.readByte? (s.start + i) :=
  Proofs.Machine.Memory.Agrees.readPacked?_eq_iff

end Silmaril.Machine.Memory
