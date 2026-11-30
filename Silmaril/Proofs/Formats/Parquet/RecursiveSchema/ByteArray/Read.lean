module

public import Silmaril.Formats.Parquet.RecursiveSchema.ByteArray.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.Thms
import Silmaril.Formats.Parquet.Plain.ByteArray.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.ByteArray

open Silmaril.Formats Parquet
open Parquet.RecursiveSchema.ByteArray
open RecursiveSchema.Repeated.PlainLeaf
open RecursiveSchema.ListPath.Chunk (Sections State)

private theorem payload_from_slots {limits : Limits} {plan : Plan} {source suffix : Bytes}
    {decoded : Chunk.Decoded Bytes} {start : State} {ceiling : Nat} {sections : Sections}
    {reps defs : List Nat}
    (slots : Chunk.SlotsWire (Plain.ByteArray.decode limits.values) plan suffix start ceiling sections reps defs decoded)
    (origin : sections.origin = .file)
    (extent : source.slice? sections.values.start (some sections.values.stop) = some suffix) :
    PayloadWire limits plan source decoded := by
  obtain ⟨bounded, values, count, lengths⟩ := Plain.ByteArray.decode_ok_iff.mp slots.physical
  have size := (Bytes.length_of_slice? extent).symm.trans (Plain.ByteArray.decode_size slots.physical)
  rw [← slots.sectionsExact] at origin extent size
  exact ⟨suffix, origin, extent, values, size,
    (Bytes.length_of_slice? extent).symm ▸ bounded, slots.definitions ▸ slots.present,
    slots.definitions ▸ count, lengths⟩

public theorem payload_on_wire {limits : Limits} {plan : Plan} {source : Bytes}
    {frame : Page.Frame} {decoded : Chunk.Decoded Bytes} {start : State} {remaining ceiling : Nat}
    (wire : Chunk.DataWire (Plain.ByteArray.decode limits.values) limits.chunk
      plan source frame start remaining ceiling decoded) :
    PayloadWire limits plan source decoded := by
  cases wire with
  | v1 checked =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, sections, _, _, slots⟩ := checked.original
    obtain ⟨_, _, _, _, origin, _, _, _, _, _, _, extent⟩ := sections.original
    exact payload_from_slots slots origin extent
  | v2 checked =>
    obtain ⟨_, parts, result, _, _, _, _, sections, _, _, _, _, slots, rfl⟩ := checked.original
    have extent := sections.slices parts.spans.values (by simp)
    have ⟨suffix, origin, original, bytes, size, bounded, present, count, lengths⟩ :=
      (payload_from_slots slots rfl extent).original
    exact ⟨suffix, origin, original, bytes, size, bounded, present, count, lengths⟩

public theorem value_at {limits : Limits} {plan : Plan} {source : Bytes} {decoded : Chunk.Decoded Bytes}
    (wire : PayloadWire limits plan source decoded) {before after : List Bytes} {value : Bytes}
    (position : decoded.values.filterMap id = before ++ value :: after) :
    let span := decoded.sections.values
    let start := span.start + (Plain.ByteArray.wire before).length
    start + 4 + value.length ≤ span.stop ∧
    source.slice? start (some (start + 4)) = some (Bytes.ofList (KBytes.unpack 4 value.length)) ∧
    source.slice? (start + 4) (some (start + 4 + value.length)) = some value := by
  dsimp only
  let span := decoded.sections.values
  let earlier := Plain.ByteArray.wire before
  let word := KBytes.unpack 4 value.length
  let start := span.start + earlier.length
  change start + 4 + value.length ≤ span.stop ∧
    source.slice? start (some (start + 4)) = some (Bytes.ofList word) ∧
    source.slice? (start + 4) (some (start + 4 + value.length)) = some value
  obtain ⟨suffix, _, original, bytes, _⟩ := wire.original
  obtain ⟨startBound, endBound, contents⟩ := Bytes.slice?_eq_some_iff.mp original
  change span.start ≤ span.stop at startBound
  change span.stop ≤ source.length at endBound
  let tail := (source.toList.drop span.start).drop (span.stop - span.start)
  have split : suffix.toList = earlier ++ (word ++ (value.toList ++ Plain.ByteArray.wire after)) := by
    rw [bytes, position]
    simp [earlier, word, Plain.ByteArray.wire, Plain.ByteArray.valueWire, List.append_assoc]
  have dropStart : source.toList.drop span.start = suffix.toList ++ tail := by
    simpa only [contents, Bytes.toList_ofList, Option.getD_some, tail] using
      (List.take_append_drop (span.stop - span.start) (source.toList.drop span.start)).symm
  have wordSize : word.length = 4 := KBytes.length_unpack 4 value.length
  have endValue : start + 4 + value.length ≤ span.stop := by
    have length := Bytes.length_of_slice? original
    rw [← Bytes.length_toList, split] at length
    simp only [List.length_append, wordSize, Bytes.length_toList, Option.getD_some] at length
    change earlier.length + (4 + (value.length + (Plain.ByteArray.wire after).length)) =
      span.stop - span.start at length
    dsimp [start]
    omega
  have atStart : source.toList.drop start = word ++ (value.toList ++ (Plain.ByteArray.wire after ++ tail)) := by
    dsimp only [start]
    rw [← List.drop_drop, dropStart, split]
    simp [List.append_assoc]
  have atValue : source.toList.drop (start + 4) = value.toList ++ (Plain.ByteArray.wire after ++ tail) := by
    rw [← List.drop_drop, atStart, ← wordSize, List.drop_left]
  refine ⟨endValue, Bytes.slice?_eq_some_iff.mpr ⟨by simp, by simp; omega, ?_⟩,
    Bytes.slice?_eq_some_iff.mpr ⟨by simp, by simp; omega, ?_⟩⟩
  · simp only [Option.getD_some, Nat.add_sub_cancel_left, atStart, ← wordSize, List.take_left]
  · simp only [Option.getD_some, Nat.add_sub_cancel_left, atValue, ← Bytes.length_toList, List.take_left,
      Bytes.ofList_toList]

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.ByteArray
