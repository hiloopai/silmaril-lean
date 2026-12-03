module

public import Silmaril.Prelude.Segment.Defs

@[expose] public section

universe u

namespace Silmaril.Proofs.Prelude.Segment

open Silmaril.PossibleString

 theorem total_point_deterministic {α : Type u} (s : Total α) :
    Deterministic s.point := by
  intro i
  simp [Total.point]

 theorem total_toList_length {α : Type u} (s : Total α) (length : Nat) :
    (s.toList length).length = length := by
  simp [Total.toList]

 theorem point_deterministic {α : Type u} (s : Segment α) :
    Deterministic s.point := by
  intro i
  by_cases h : s.start ≤ i ∧ i < s.start + s.len
  · intro a ha b hb
    simp [Segment.point, h] at ha hb
    exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
  · simp [Segment.point, h]

 theorem read?_eq_none_iff {α : Type u} (s : Segment α) (i : Nat) :
    s.read? i = none ↔ i ∉ s.interval := by
  by_cases h : s.start ≤ i ∧ i < s.start + s.len <;> simp [Segment.read?, Segment.interval, h]

 theorem support_eq_interval {α : Type u} (s : Segment α) :
    support s.point = s.interval := by
  ext i
  by_cases h : s.start ≤ i ∧ i < s.start + s.len
  · simp [support, Segment.point, Segment.interval, h]
  · simp [support, Segment.point, Segment.interval, h]

 theorem toList_ofList {α : Type u} (start : Nat) (values : List α) :
    (Segment.ofList start values).toList = values := by
  simp [Segment.ofList, Segment.toList]

 theorem restrict_subset {α : Type u} (p : Point α) (start len : Nat) :
    support (Segment.restrict p start len) ⊆ Set.Ico start (start + len) := by
  intro i hi
  by_cases h : start ≤ i ∧ i < start + len
  · exact h
  · simp [support, Segment.restrict, h] at hi

 theorem restrict_deterministic {α : Type u} {p : Point α} (hp : Deterministic p)
    (start len : Nat) : Deterministic (Segment.restrict p start len) := by
  intro i
  by_cases h : start ≤ i ∧ i < start + len
  · simpa [Segment.restrict, h] using hp i
  · simp [Segment.restrict, h]

 theorem toByteArray_ofByteArray (start : Nat) (bytes : ByteArray) :
    (Segment.ofByteArray start bytes).toByteArray = bytes := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [Segment.toByteArray, Segment.ofByteArray]
  rw [Array.toList_ofFn]
  exact List.ofFn_get bytes.data.toList

end Silmaril.Proofs.Prelude.Segment
