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

theorem packedSlice?_bytes {Ann Tag : Type} {n len off : Nat}
    (segment : PackedSegment Ann Tag n) (result : PackedNat (8 * len))
    (h : segment.packedSlice? off len = some result) :
    result.toListLE = (segment.bytes.drop off).take len := by
  have hs : off + len ≤ n := by
    by_contra hn
    simp [Segment.packedSlice?, hn] at h
  have hsome := h
  simp [Segment.packedSlice?, hs] at hsome
  have hlen : ((segment.bytes.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]
    rw [Segment.bytes_length_eq]
    omega
  have hlen' : ((segment.bytes.drop off).take len).length = (8 * len) / 8 := by
    rw [hlen]
    omega
  exact PackedNat.toListLE_of_ofListLE?_of_length hsome hlen'

theorem packedSplitAt?_bytes {Ann Tag : Type} {n cut : Nat}
    (segment : PackedSegment Ann Tag n) (left : PackedNat (8 * cut))
    (right : PackedNat (8 * (n - cut)))
    (h : segment.packedSplitAt? cut = some (left, right)) :
    left.toListLE = segment.bytes.take cut ∧ right.toListLE = segment.bytes.drop cut := by
  have hc : cut ≤ n := by
    by_contra hn
    simp [Segment.packedSplitAt?, hn] at h
  simp [Segment.packedSplitAt?, hc] at h
  cases hsL : segment.packedSlice? 0 cut with
  | none => simp [hsL] at h
  | some l =>
      cases hsR : segment.packedSlice? cut (n - cut) with
      | none => simp [hsL, hsR] at h
      | some r =>
          have hp : (some (l, r) : Option (PackedNat (8 * cut) ×
              PackedNat (8 * (n - cut)))) = some (left, right) := by
            simpa [Segment.packedSplitAt?, hc, hsL, hsR] using h
          have heq := Option.some.inj hp
          have hl : l = left := congrArg Prod.fst heq
          have hr : r = right := congrArg Prod.snd heq
          have hdrop : (segment.bytes.drop cut).length ≤ n - cut := by
            rw [List.length_drop, Segment.bytes_length_eq]
            omega
          have htake : (segment.bytes.drop cut).take (n - cut) = segment.bytes.drop cut :=
            List.take_of_length_le hdrop
          exact ⟨(by simpa [← hl] using packedSlice?_bytes segment l hsL),
            by simpa [← hr, htake] using packedSlice?_bytes segment r hsR⟩

end Silmaril.Proofs.Prelude.TaggedSegments

