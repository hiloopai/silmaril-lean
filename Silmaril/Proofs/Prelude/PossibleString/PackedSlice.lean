module

public import Silmaril.Prelude.PossibleString.PackedSlice.Defs
public import Silmaril.Prelude.PossibleString.Packing.Thms
public import Silmaril.Prelude.PossibleString.Agreement.Defs
public import Silmaril.Prelude.PackedNat.Thms
public import Silmaril.Prelude.PackedNat.Bytes.Thms

public section

namespace Silmaril.Proofs.Prelude.PossibleString.PackedSlice

open Silmaril Silmaril.PossibleString Silmaril.PossibleString.PackedSlice

variable {p q : BytePoint}

theorem toListLE_eq_ofFn {len : Nat} (v : PackedNat (8 * len)) :
    v.toListLE = List.ofFn (fun i : Fin len => v.getByte i) := by
  apply List.ext_getElem
  · rw [PackedNat.length_toListLE, List.length_ofFn]; omega
  · intro i h1 h2
    rw [PackedNat.getElem_toListLE, List.getElem_ofFn]

theorem agrees_iff (p : BytePoint) (s : Span.Absolute) (v : PackedNat (8 * s.length)) :
    Agrees p s v ↔ ∀ i < s.length, v.getByte i ∈ p (s.start + i) := by
  refine Iff.trans (mem_packWindowLE_iff (w := pointWindow p s.start s.length) (x := v)) ?_
  constructor
  · rintro ⟨values, hv, hx⟩ i hi
    have hx' : v.toListLE = List.ofFn (fun j : Fin s.length => values j) := hx
    have h2 : v.toListLE[i]? = (List.ofFn (fun j : Fin s.length => values j))[i]? := by
      rw [hx']
    rw [PackedNat.getElem?_toListLE v (by omega)] at h2
    have : v.getByte i = values ⟨i, hi⟩ := by simp [hi] at h2; exact h2
    rw [this]
    exact hv ⟨i, hi⟩
  · intro h
    exact ⟨fun i => v.getByte i, fun i => h i i.2, toListLE_eq_ofFn v⟩

theorem agrees_iff_observes (p : BytePoint) (s : Span.Absolute) (v : PackedNat (8 * s.length)) :
    Agrees p s v ↔ Observes p ⟨s.start, s.length, fun j => {v.getByte j}⟩ := by
  rw [agrees_iff]
  constructor
  · intro h j x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h j j.2
  · intro h i hi
    exact h ⟨i, hi⟩ rfl

theorem getByte_ofListLEWrap_single (b : UInt8) :
    (PackedNat.ofListLEWrap [b] : PackedNat (8 * 1)).getByte 0 = b := by
  rw [PackedNat.getByte_of_ofListLE? (PackedNat.ofListLE?_eq_some_ofListLEWrap (by simp))]
  rfl

theorem mem_iff_read_one (p : BytePoint) (a : Nat) (b : UInt8) :
    b ∈ p a ↔ ∃ v ∈ read p ⟨a, 1⟩, v.getByte 0 = b := by
  constructor
  · intro h
    refine ⟨PackedNat.ofListLEWrap [b], (agrees_iff _ _ _).mpr fun i hi => ?_,
      getByte_ofListLEWrap_single b⟩
    obtain rfl : i = 0 := by simp at hi; omega
    rw [getByte_ofListLEWrap_single]
    simpa using h
  · rintro ⟨v, hv, rfl⟩
    simpa using (agrees_iff _ _ _).mp hv 0 Nat.one_pos

theorem read_zero (p : BytePoint) (a : Nat) : read p ⟨a, 0⟩ = {0} := by
  ext v
  rw [Set.mem_singleton_iff]
  constructor
  · intro _
    apply PackedNat.ext
    have := v.isLt
    simp only [Nat.mul_zero, Nat.pow_zero] at this
    exact Nat.lt_one_iff.mp this
  · rintro rfl
    exact (agrees_iff _ _ _).mpr fun i hi => absurd hi (Nat.not_lt_zero _)

theorem read_eq_empty_iff (p : BytePoint) (s : Span.Absolute) :
    read p s = ∅ ↔ ∃ i < s.length, p (s.start + i) = ∅ := by
  show packWindowLE (pointWindow p s.start s.length) = ∅ ↔ _
  rw [packWindowLE_empty_iff_hole]
  exact ⟨fun ⟨i, h⟩ => ⟨i, i.2, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

theorem read_subsingleton {s : Span.Absolute}
    (h : ∀ i < s.length, (p (s.start + i)).Subsingleton) : (read p s).Subsingleton :=
  packWindowLE_subsingleton fun i => h i i.2

theorem getByte_sub {bits : Nat} (v : PackedNat bits) {off len i : Nat} (hi : i < len)
    (hfit : off + len ≤ bits / 8) : (sub v off len).getByte i = v.getByte (off + i) := by
  have hl : ((v.toListLE.drop off).take len).length = len := by
    simp only [List.length_take, List.length_drop, PackedNat.length_toListLE]
    omega
  rw [sub, PackedNat.getByte_of_ofListLE?
    (PackedNat.ofListLE?_eq_some_ofListLEWrap (by rw [hl]; omega))]
  rw [List.getElem?_take]
  simp only [hi, ↓reduceIte]
  rw [List.getElem?_drop, PackedNat.getElem?_toListLE v (by omega)]
  rfl

theorem agrees_sub_of_within {s t : Span.Absolute} {v : PackedNat (8 * s.length)}
    (h : Agrees p s v) (ht : t.Within s) :
    Agrees p t (sub v (t.start - s.start) t.length) := by
  rw [agrees_iff] at h ⊢
  intro i hi
  obtain ⟨h1, h2⟩ := ht
  simp only [Span.Absolute.stop] at h2
  rw [getByte_sub v hi (by omega)]
  have := h (t.start - s.start + i) (by omega)
  rwa [show s.start + (t.start - s.start + i) = t.start + i by omega] at this

theorem getByte_join {n k : Nat} (a : PackedNat (8 * n)) (b : PackedNat (8 * k)) (i : Nat) :
    (join a b).getByte i = if i < n then a.getByte i else b.getByte (i - n) := by
  have := PackedNat.getByte_join a b (by omega) i
  rw [show 8 * n / 8 = n by omega] at this
  exact this

theorem agrees_join_iff {a n k : Nat} (v₁ : PackedNat (8 * n)) (v₂ : PackedNat (8 * k)) :
    Agrees p ⟨a, n + k⟩ (join v₁ v₂) ↔ Agrees p ⟨a, n⟩ v₁ ∧ Agrees p ⟨a + n, k⟩ v₂ := by
  simp only [agrees_iff]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by omega)
      simp only [getByte_join, show i < n from hi, ↓reduceIte] at this
      exact this
    · have := h (n + i) (by omega)
      simp only [getByte_join, show ¬ n + i < n by omega, ↓reduceIte,
        Nat.add_sub_cancel_left] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h₁, h₂⟩ i hi
    rw [getByte_join]
    split
    · exact h₁ i ‹_›
    · have := h₂ (i - n) (by omega)
      simpa [show a + n + (i - n) = a + i by omega] using this

theorem join_sub {n k : Nat} (v : PackedNat (8 * (n + k))) : join (sub v 0 n) (sub v n k) = v := by
  apply PackedNat.ext_getByte
  intro i
  show (join _ _).getByte i = v.getByte i
  rw [getByte_join]
  split
  · rw [getByte_sub v ‹_› (by omega), Nat.zero_add]
  · by_cases hk : i - n < k
    · rw [getByte_sub v hk (by omega), show n + (i - n) = i by omega]
    · rw [PackedNat.getByte_eq_zero _ (by omega), PackedNat.getByte_eq_zero v (by omega)]

theorem mem_read_append_iff {a n k : Nat} (v : PackedNat (8 * (n + k))) :
    v ∈ read p ⟨a, n + k⟩ ↔
      ∃ v₁ ∈ read p ⟨a, n⟩, ∃ v₂ ∈ read p ⟨a + n, k⟩, join v₁ v₂ = v := by
  constructor
  · intro h
    have h' : Agrees p ⟨a, n + k⟩ (join (sub v 0 n) (sub v n k)) := by rw [join_sub]; exact h
    obtain ⟨h₁, h₂⟩ := (agrees_join_iff _ _).mp h'
    exact ⟨_, h₁, _, h₂, join_sub v⟩
  · rintro ⟨v₁, h₁, v₂, h₂, rfl⟩
    exact (agrees_join_iff v₁ v₂).mpr ⟨h₁, h₂⟩

theorem within_one {s : Span.Absolute} {i : Nat} (hi : i < s.length) :
    (⟨s.start + i, 1⟩ : Span.Absolute).Within s :=
  ⟨by simp, by simp only [Span.Absolute.stop]; omega⟩

theorem mem_range_iff {s : Span.Absolute} {a : Nat} :
    a ∈ Range s.start s.stop ↔ ∃ i < s.length, s.start + i = a := by
  rw [Range, Set.mem_Ico]
  simp only [Span.Absolute.stop]
  exact ⟨fun ⟨h1, h2⟩ => ⟨a - s.start, by omega, by omega⟩, fun ⟨i, hi, he⟩ => ⟨by omega, by omega⟩⟩

theorem read_subset_iff {s : Span.Absolute} :
    (∀ t : Span.Absolute, t.Within s → read p t ⊆ read q t) ↔
      SubOn (Range s.start s.stop) p q := by
  constructor
  · intro h a ha b hb
    obtain ⟨i, hi, rfl⟩ := mem_range_iff.mp ha
    obtain ⟨v, hv, rfl⟩ := (mem_iff_read_one p _ b).mp hb
    exact (mem_iff_read_one q _ _).mpr ⟨v, h _ (within_one hi) hv, rfl⟩
  · intro h t ht v hv
    have hv' : Agrees p t v := hv
    show Agrees q t v
    rw [agrees_iff] at hv' ⊢
    intro i hi
    obtain ⟨h1, h2⟩ := ht
    simp only [Span.Absolute.stop] at h2
    exact h _ (mem_range_iff.mpr ⟨t.start - s.start + i, by omega, by omega⟩) (hv' i hi)

theorem read_eq_iff {s : Span.Absolute} :
    (∀ t : Span.Absolute, t.Within s → read p t = read q t) ↔
      AgreeOn (Range s.start s.stop) p q := by
  constructor
  · intro h a ha
    have h₁ := read_subset_iff.mp (fun t ht => (h t ht).le) a ha
    have h₂ := read_subset_iff.mp (fun t ht => (h t ht).ge) a ha
    exact Set.Subset.antisymm h₁ h₂
  · intro h t ht
    apply Set.Subset.antisymm
    · exact read_subset_iff.mpr (fun a ha => (h a ha).le) t ht
    · exact read_subset_iff.mpr (fun a ha => (h a ha).ge) t ht

end Silmaril.Proofs.Prelude.PossibleString.PackedSlice
