module

public import Silmaril.Machine.Memory.Agrees.Defs
public import Silmaril.Machine.Memory.Thms
public import Silmaril.Prelude.PossibleString.PackedSlice.Thms
public import Silmaril.Prelude.PackedNat.Bytes.Thms

public section

namespace Silmaril.Proofs.Machine.Memory.Agrees

open Silmaril Silmaril.Machine Silmaril.PossibleString

variable {m m' : Memory}

theorem mem_point (m : Memory) (a : Nat) (b : UInt8) :
    b ∈ m.point a ↔ m.readByte? a = some b :=
  (m.readByte?_iff a b).symm

theorem agrees_iff (m : Memory) (s : Span.Absolute) (v : PackedNat (8 * s.length)) :
    m.toExtension.Agrees s v ↔ ∀ i < s.length, m.readByte? (s.start + i) = some (v.getByte i) := by
  rw [m.toNondet.coherent, PackedSlice.agrees_iff]
  simp only [mem_point]

theorem readBytes?_eq_some_iff (m : Memory) : ∀ (a n : Nat) (bs : List UInt8),
    m.readBytes? a n = some bs ↔ bs.length = n ∧ ∀ i < n, m.readByte? (a + i) = bs[i]?
  | a, 0, bs => by
    simp only [Memory.readBytes?, Option.some.injEq, Nat.not_lt_zero, false_imp_iff,
      implies_true, and_true]
    exact ⟨fun h => h ▸ rfl, fun h => (List.length_eq_zero_iff.mp h).symm⟩
  | a, n + 1, bs => by
    simp only [Memory.readBytes?, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    constructor
    · rintro ⟨b, hb, rest, hrest, rfl⟩
      obtain ⟨hl, hr⟩ := (readBytes?_eq_some_iff m (a + 1) n rest).mp hrest
      refine ⟨by simp [hl], fun i hi => ?_⟩
      cases i with
      | zero => simpa using hb
      | succ j =>
        have := hr j (by omega)
        rw [show a + (j + 1) = a + 1 + j by omega]
        simpa using this
    · rintro ⟨hl, h⟩
      cases bs with
      | nil => simp at hl
      | cons b rest =>
        refine ⟨b, by simpa using h 0 (by omega), rest,
          (readBytes?_eq_some_iff m (a + 1) n rest).mpr ⟨by simpa using hl, fun j hj => ?_⟩, rfl⟩
        have := h (j + 1) (by omega)
        rw [show a + (j + 1) = a + 1 + j by omega] at this
        simpa using this

theorem readPacked?_eq_some_iff (m : Memory) (s : Span.Absolute) (v : PackedNat (8 * s.length)) :
    m.readPacked? s = some v ↔ m.toExtension.Agrees s v := by
  rw [agrees_iff]
  simp only [Memory.readPacked?, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨bs, hbs, hv⟩ i hi
    obtain ⟨hl, hr⟩ := (readBytes?_eq_some_iff m _ _ bs).mp hbs
    rw [hr i hi, PackedNat.getByte_of_ofListLE? hv, List.getElem?_eq_getElem (by omega)]
    rfl
  · intro h
    refine ⟨v.toListLE, (readBytes?_eq_some_iff m _ _ _).mpr
      ⟨by rw [PackedNat.length_toListLE]; omega, fun i hi => ?_⟩,
      PackedNat.ofListLE?_toListLE (by omega) v⟩
    rw [PackedNat.getElem?_toListLE v (by omega)]
    exact h i hi

theorem readPacked?_eq_none_iff (m : Memory) (s : Span.Absolute) :
    m.readPacked? s = none ↔ PackedSlice.read m.point s = ∅ := by
  constructor
  · intro h
    ext v
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hv
    rw [(readPacked?_eq_some_iff m s v).mpr ((m.toNondet.coherent _ _).mpr hv)] at h
    cases h
  · intro h
    cases hr : m.readPacked? s with
    | none => rfl
    | some v =>
      have hv : v ∈ PackedSlice.read m.point s :=
        (m.toNondet.coherent _ _).mp ((readPacked?_eq_some_iff m s v).mp hr)
      rw [h] at hv
      exact hv.elim

theorem point_eq_empty_iff (m : Memory) (a : Nat) : m.point a = ∅ ↔ m.readByte? a = none := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [mem_point]
  cases m.readByte? a <;> simp

theorem readPacked?_eq_none_iff_hole (m : Memory) (s : Span.Absolute) :
    m.readPacked? s = none ↔ ∃ i < s.length, m.readByte? (s.start + i) = none := by
  rw [readPacked?_eq_none_iff, PackedSlice.read_eq_empty_iff]
  simp only [point_eq_empty_iff]

theorem readPacked?_one (m : Memory) (a : Nat) :
    (m.readPacked? ⟨a, 1⟩).map (·.getByte 0) = m.readByte? a := by
  cases hr : m.readPacked? ⟨a, 1⟩ with
  | none =>
    obtain ⟨i, hi, hm⟩ := (readPacked?_eq_none_iff_hole m _).mp hr
    obtain rfl : i = 0 := by simp at hi; omega
    simpa using hm.symm
  | some v =>
    have := (agrees_iff m _ v).mp ((readPacked?_eq_some_iff m _ v).mp hr) 0 Nat.one_pos
    simpa using this.symm

theorem readPacked?_zero (m : Memory) (a : Nat) : m.readPacked? ⟨a, 0⟩ = some 0 :=
  (readPacked?_eq_some_iff m _ 0).mpr ((agrees_iff m _ 0).mpr fun _ hi => absurd hi (Nat.not_lt_zero _))

theorem readPacked?_of_within {s t : Span.Absolute} {v : PackedNat (8 * s.length)}
    (h : m.readPacked? s = some v) (ht : t.Within s) :
    m.readPacked? t = some (PackedSlice.sub v (t.start - s.start) t.length) :=
  (readPacked?_eq_some_iff m t _).mpr
    ((m.coherent _ _).mpr (PackedSlice.agrees_sub_of_within
      ((m.coherent _ _).mp ((readPacked?_eq_some_iff m s v).mp h)) ht))

theorem readPacked?_join_iff {a n k : Nat} (v₁ : PackedNat (8 * n)) (v₂ : PackedNat (8 * k)) :
    m.readPacked? ⟨a, n + k⟩ = some (PackedSlice.join v₁ v₂) ↔
      m.readPacked? ⟨a, n⟩ = some v₁ ∧ m.readPacked? ⟨a + n, k⟩ = some v₂ := by
  rw [readPacked?_eq_some_iff, readPacked?_eq_some_iff, readPacked?_eq_some_iff]
  constructor
  · intro h
    have hp := PackedSlice.agrees_join_iff v₁ v₂ |>.mp ((m.coherent _ _).mp h)
    exact ⟨(m.coherent _ _).mpr hp.1, (m.coherent _ _).mpr hp.2⟩
  · intro h
    apply (m.coherent _ _).mpr
    exact PackedSlice.agrees_join_iff v₁ v₂ |>.mpr
      ⟨(m.coherent _ _).mp h.1, (m.coherent _ _).mp h.2⟩

theorem readPacked?_subset_iff {s : Span.Absolute} :
    (∀ t : Span.Absolute, t.Within s → ∀ v, m.readPacked? t = some v → m'.readPacked? t = some v) ↔
      ∀ i < s.length, ∀ b, m.readByte? (s.start + i) = some b →
        m'.readByte? (s.start + i) = some b := by
  have key : (∀ t : Span.Absolute, t.Within s →
      ∀ v, m.readPacked? t = some v → m'.readPacked? t = some v) ↔
      ∀ t : Span.Absolute, t.Within s → PackedSlice.read m.point t ⊆ PackedSlice.read m'.point t := by
    constructor
    · intro h t ht v hv
      exact (m'.coherent _ _).mp
        ((readPacked?_eq_some_iff m' t v).mp
          (h t ht v ((readPacked?_eq_some_iff m t v).mpr
            ((m.coherent _ _).mpr hv))))
    · intro h t ht v hv
      exact (readPacked?_eq_some_iff m' t v).mpr
        ((m'.coherent _ _).mpr
          (h t ht ((m.coherent _ _).mp ((readPacked?_eq_some_iff m t v).mp hv))))
  rw [key, PackedSlice.read_subset_iff]
  constructor
  · intro h i hi b hb
    have := h (s.start + i) (Set.mem_Ico.mpr ⟨by omega, by simp only [Span.Absolute.stop]; omega⟩)
      ((mem_point _ _ _).mpr hb)
    exact (mem_point _ _ _).mp this
  · intro h a ha b hb
    obtain ⟨ha₁, ha₂⟩ := Set.mem_Ico.mp ha
    simp only [Span.Absolute.stop] at ha₂
    have e : s.start + (a - s.start) = a := by omega
    have := h (a - s.start) (by omega) b
    rw [e] at this
    exact (mem_point _ _ _).mpr (this ((mem_point _ _ _).mp hb))

theorem readPacked?_eq_iff {s : Span.Absolute} :
    (∀ t : Span.Absolute, t.Within s → m.readPacked? t = m'.readPacked? t) ↔
      ∀ i < s.length, m.readByte? (s.start + i) = m'.readByte? (s.start + i) := by
  constructor
  · intro h i hi
    have h₁ := readPacked?_subset_iff.mp (fun t ht v hv => (h t ht) ▸ hv) i hi
    have h₂ := (readPacked?_subset_iff (m := m') (m' := m)).mp (fun t ht v hv => (h t ht).symm ▸ hv) i hi
    cases hm : m.readByte? (s.start + i) with
    | none =>
      cases hm' : m'.readByte? (s.start + i) with
      | none => rfl
      | some b => rw [h₂ b hm'] at hm; cases hm
    | some b => exact (h₁ b hm).symm
  · intro h t ht
    have sub : ∀ {m₁ m₂ : Memory}, (∀ i < s.length, m₁.readByte? (s.start + i) = m₂.readByte? (s.start + i)) →
        ∀ v, m₁.readPacked? t = some v → m₂.readPacked? t = some v := fun hh =>
      readPacked?_subset_iff.mpr (fun i hi b hb => (hh i hi) ▸ hb) t ht
    apply Option.ext
    intro v
    exact ⟨sub h v, sub (fun i hi => (h i hi).symm) v⟩

end Silmaril.Proofs.Machine.Memory.Agrees
