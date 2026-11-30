module

public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Defs
import Silmaril.Formats.Arrow.Writer.Thms
import Init.Data.List.Scan.Lemmas

@[expose] public section

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer

private theorem part_extent (part : Part) : part.encode.len = part.size := by
  cases part with
  | validity => exact Writer.emitBitmap_length _
  | words => exact Writer.emitWords_length _ _
  | bits values => simpa [Part.encode, Part.size] using
      Writer.emitBitmap_length (values.map fun bit => if bit then some () else none)
  | binaryOffsets sizes within =>
    simp [Part.encode, Part.size, Writer.emitWords_length, listOffsets]
  | octets windows =>
    simp [Part.encode, Part.size, Writer.emitWords_length, List.length_flatten, Function.comp_def]

private theorem part_wf (part : Part) : part.encode.wf = true := by
  cases part with
  | validity => exact Writer.emitWords_wf _ _
  | words => exact Writer.emitWords_wf _ _
  | bits => exact Writer.emitWords_wf _ _
  | binaryOffsets => exact Writer.emitWords_wf _ _
  | octets => exact Writer.emitWords_wf _ _

theorem bit_at (values : List Bool) (index : Nat) (bound : index < values.length) :
    Body.validAt (Part.bits values).encode index = some values[index] := by
  have bit := Writer.emitBitmap_valid
    (values.map fun value => if value then some () else none) index (by simpa using bound)
  simp only [List.getElem_map] at bit
  rw [Part.encode, bit]
  cases values[index] <;> rfl

theorem offset_at (sizes : List Nat) {index : Nat} (bound : index ≤ sizes.length) :
    (listOffsets sizes)[index]? = some (sizes.take index).sum := by
  simp [listOffsets, List.getElem?_scanl, bound, List.sum_eq_foldl_nat]

theorem binary_offset_at {sizes : List Nat} (within : sizes.sum < 2^31)
    {index : Nat} (bound : index ≤ sizes.length) :
    (Part.binaryOffsets sizes within).encode.readLE (4 * index) 4 =
      some (sizes.take index).sum ∧ (sizes.take index).sum < 2^31 := by
  have total := congrArg List.sum (List.take_append_drop index sizes)
  rw [List.sum_append] at total
  have signed : (sizes.take index).sum < 2^31 := by omega
  have inRange : index < (listOffsets sizes).length := by simp [listOffsets]; omega
  have exact := offset_at sizes bound
  rw [List.getElem?_eq_getElem inRange] at exact
  refine ⟨?_, signed⟩
  rw [Part.encode, Writer.readLE_emitWords _ _ _ inRange, Option.some.inj exact,
    Nat.mod_eq_of_lt (by omega)]

theorem binary_window {windows : List (List UInt8)} (within : (windows.map List.length).sum < 2^31)
    {index : Nat} (bound : index < windows.length) :
    let offsets := (Part.binaryOffsets (windows.map List.length) within).encode
    let data := (Part.octets windows).encode
    let lo := ((windows.take index).map List.length).sum
    let hi := lo + windows[index].length
    offsets.readLE (4 * index) 4 = some lo ∧ offsets.readLE (4 * (index + 1)) 4 = some hi ∧
      hi < 2^31 ∧ (data.toList.drop lo).take (hi - lo) = windows[index] := by
  dsimp only
  have here : index ≤ (windows.map List.length).length := by simp; omega
  have after : index + 1 ≤ (windows.map List.length).length := by simpa using Nat.succ_le_of_lt bound
  have ⟨lo, _⟩ := binary_offset_at within here
  have ⟨hi, signed⟩ := binary_offset_at within after
  have step : (((windows.map List.length).take (index + 1)).sum) =
      ((windows.take index).map List.length).sum + windows[index].length := by
    have mapped : index < (windows.map List.length).length := by simpa using bound
    rw [List.take_succ_eq_append_getElem mapped]
    simp
  refine ⟨by simpa only [List.map_take] using lo, hi.trans (congrArg some step), step ▸ signed, ?_⟩
  have pieces := List.take_append_drop index windows
  rw [List.drop_eq_getElem_cons bound] at pieces
  have data := congrArg List.flatten pieces
  simp only [List.flatten_append, List.flatten_cons] at data
  have prefixLength : ((windows.take index).flatten).length = ((windows.take index).map List.length).sum :=
    List.length_flatten
  rw [Part.encode, Writer.emitBytes_bytes, ← data, ← prefixLength, List.drop_append_length,
    Nat.add_sub_cancel_left, List.take_append_length]

theorem binary_admitted {limits : Formats.Arrow.RecursiveSchema.Batch.Limits} {node : Nat}
    {plan next : Plan} {windows : List (List UInt8)}
    (accepted : appendBinary limits node plan windows = .ok next) :
    ∃ within : (windows.map List.length).sum < 2^31,
      next.parts = (plan.parts.push (.binaryOffsets (windows.map List.length) within)).push (.octets windows) ∧
      next.bodyBytes ≤ limits.schema.ipc.bodyBytes := by
  unfold appendBinary at accepted
  dsimp only at accepted
  split at accepted
  · rename_i within
    let bytes := plan.bodyBytes + padded (Part.binaryOffsets (windows.map List.length) within).size +
      padded (Part.octets windows).size
    change (checkBody limits bytes >>= _) = .ok next at accepted
    cases h : checkBody limits bytes with
    | error => simp [h, bind, Except.bind] at accepted
    | ok value =>
      have cap : bytes ≤ limits.schema.ipc.bodyBytes := by
        unfold checkBody at h
        split at h
        · contradiction
        · split at h
          · contradiction
          · omega
      simp [h, bind, Except.bind, pure, Except.pure] at accepted
      cases accepted
      exact ⟨within, rfl, cap⟩
  · contradiction

theorem encode_wire (rowCount : Nat) (planned : Plan) :
    EncodingWire rowCount planned (encode rowCount planned) := by
  let pieces := planned.parts.toList.map Part.encode
  refine ⟨rfl, rfl, ?_, ?_, Writer.packBuffers_aligned 0 pieces, ?_⟩
  · change (Writer.packBuffers 0 pieces).1.length = planned.parts.size
    rw [Writer.packBuffers_count]
    simp [pieces]
  · change (Writer.packBuffers 0 pieces).2.len = planned.bodyBytes
    rw [Writer.packBuffers_length, planned.bodyExtent]
    simp [pieces, partsExtent, List.map_map, Function.comp_def, part_extent, padded]
  · apply Writer.packBuffers_exact
    intro piece member
    obtain ⟨part, _, rfl⟩ := List.mem_map.mp member
    exact part_wf part

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer
