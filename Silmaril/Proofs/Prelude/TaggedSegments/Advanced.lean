module

public import Silmaril.Prelude.TaggedSegments.Advanced
public import Silmaril.Prelude.PackedNat.Bytes.Thms

@[expose] public section

namespace Silmaril.Proofs.Prelude.TaggedSegments

open Silmaril.TaggedSegments

theorem sliceBytes?_eq_some_iff {F : LeafFamily} {Ann Tag : Type} {n : Nat}
    (segment : Segment F Ann Tag n) (off len : Nat) (bs : List UInt8) :
    segment.sliceBytes? off len = some bs ↔
      off + len ≤ n ∧ bs = (segment.bytes.drop off).take len := by
  by_cases hb : off + len ≤ n
  · constructor
    · intro h
      simp [Segment.sliceBytes?, hb] at h
      exact ⟨hb, h.symm⟩
    · rintro ⟨-, rfl⟩
      simp [Segment.sliceBytes?, hb]
  · simp [Segment.sliceBytes?, hb]

theorem splitBytes?_eq_some_iff {F : LeafFamily} {Ann Tag : Type} {n : Nat}
    (segment : Segment F Ann Tag n) (cut : Nat) (left right : List UInt8) :
    segment.splitBytes? cut = some (left, right) ↔
      cut ≤ n ∧ left = segment.bytes.take cut ∧ right = segment.bytes.drop cut := by
  by_cases hb : cut ≤ n
  · constructor
    · intro h
      simp [Segment.splitBytes?, hb] at h
      exact ⟨hb, h.1.symm, h.2.symm⟩
    · rintro ⟨-, rfl, rfl⟩
      simp [Segment.splitBytes?, hb]
  · simp [Segment.splitBytes?, hb]

end Silmaril.Proofs.Prelude.TaggedSegments

