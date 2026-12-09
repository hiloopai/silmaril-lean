module

public import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Defs
import Silmaril.Formats.Compression.Lz4Frame.Multi.Thms
import Silmaril.Prelude.Bytes.Digits.Thms

public section

namespace Silmaril.Proofs.Formats.Compression.Lz4Frame.Multi.Writer

open Silmaril.Formats.Compression.Lz4Frame
open Silmaril.Formats.Compression.Lz4Frame.Multi.Writer

theorem preflight_refusal {limits : Limits} {input : ByteArray} {cause : Multi.Writer.Error}
    (refused : preflight limits input.size = .error cause) : emit limits input = .error cause := by
  unfold emit Internal.emitChecked
  split
  · rename_i seen same
    have : seen = cause := Except.error.inj (same.symm.trans refused)
    cases this
    rfl
  · rename_i bounds admitted
    rw [refused] at admitted
    contradiction

theorem emit_readback {limits : Limits} {input : ByteArray} {wire : List UInt8}
    (written : emit limits input = .ok wire) : Readback limits input wire := by
  unfold emit at written
  cases checked : Internal.emitChecked limits input with
  | error => simp [checked, Except.map] at written
  | ok result =>
    simp [checked, Except.map] at written
    exact written ▸ result.property

theorem emit_wire {limits : Limits} {input : ByteArray} {wire : List UInt8}
    (written : emit limits input = .ok wire) :
    ∃ bounds, preflight limits input.size = .ok bounds ∧
      Multi.CountedWire bounds wire (blockCount input.size) input.data.toList := by
  obtain ⟨bounds, admitted, decoded⟩ := (emit_readback written).decoded
  exact ⟨bounds, admitted, Multi.decodeCounted_sound decoded⟩

private theorem storedBlock_length (payload : List UInt8) :
    (Internal.storedBlock payload).bytes.length = payload.length + 8 := by
  simp [Internal.storedBlock, Block.bytes, checksum, KBytes.length_unpack]
  omega

theorem storedBlock_at {blocks : List Block} {input : List UInt8}
    (shape : StoredBlocks blocks input) {index : Nat} {block : Block}
    (selected : blocks[index]? = some block) :
    block.payload = (input.drop (index * blockSize)).take blockSize ∧
    block.bytes.length = block.payload.length + 8 ∧
    ((blocks.flatMap Block.bytes).drop (index * (blockSize + 8))).take block.bytes.length =
      block.bytes := by
  induction blocks generalizing input index with
  | nil => simp at selected
  | cons first rest ih =>
    obtain ⟨_, tag, payload, check, tail⟩ := shape
    have firstBytes : first.bytes.length = (input.take blockSize).length + 8 := by
      simp only [Block.bytes, List.length_append, tag, payload, check, checksum, KBytes.length_unpack]
      omega
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
      subst first
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Nat.zero_mul, List.drop_zero] using payload
      · rw [payload, firstBytes]
      · simp only [List.flatMap_cons, Nat.zero_mul, List.drop_zero, List.take_left]
    | succ index =>
      simp only [List.getElem?_cons_succ] at selected
      have room : blockSize ≤ input.length := by
        cases rest with
        | nil => simp at selected
        | cons next later =>
          have positive := tail.1
          rw [List.length_take, List.length_drop] at positive
          have restPositive := Nat.lt_of_lt_of_le positive (Nat.min_le_right ..)
          exact Nat.le_of_lt (Nat.sub_pos_iff_lt.mp restPositive)
      have full : first.bytes.length = blockSize + 8 := by
        rw [firstBytes, List.length_take, Nat.min_eq_left room]
      obtain ⟨value, length, extent⟩ := ih tail selected
      refine ⟨?_, length, ?_⟩
      · simpa only [List.drop_drop, Nat.succ_mul, Nat.add_comm (blockSize)] using value
      · rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm _ (blockSize + 8),
          ← List.drop_drop, List.drop_left' full]
        exact extent

private theorem blockSize_positive : 0 < blockSize := by change 0 < 65536; omega

private theorem count_zero {width size : Nat} (positive : 0 < width)
    (zero : 0 = (size + width - 1) / width) : size = 0 := by
  have small := Nat.lt_of_div_eq_zero positive zero.symm
  omega

private theorem count_succ {width size count : Nat} (positive : 0 < width)
    (exact : count + 1 = (size + width - 1) / width) :
    0 < size ∧ count = (size - width + width - 1) / width := by
  have nonempty : 0 < size := by
    by_cases empty : size = 0
    · rw [empty, Nat.zero_add, Nat.div_eq_of_lt (show width - 1 < width by omega)] at exact
      omega
    · omega
  refine ⟨nonempty, ?_⟩
  by_cases full : width ≤ size
  · have addWidth : size + width - 1 = (size - width + width - 1) + width := by omega
    rw [addWidth, Nat.add_div_right _ positive] at exact
    omega
  · have one : (size + width - 1) / width = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [one] at exact
    have empty : size - width = 0 := by omega
    rw [empty, Nat.zero_add, Nat.div_eq_of_lt (show width - 1 < width by omega)]
    omega

private theorem storedBlocks_exact (input : List UInt8) (count : Nat)
    (exact : count = blockCount input.length) :
    let blocks := Internal.storedBlocks count input
    StoredBlocks blocks input ∧ blocks.length = count ∧
      (blocks.map Block.payload).flatten = input ∧
      (blocks.flatMap Block.bytes).length = input.length + 8 * count := by
  induction count generalizing input with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (count_zero blockSize_positive exact)
    simp only [empty, Internal.storedBlocks, StoredBlocks, List.length_nil, List.map_nil,
      List.flatten_nil, List.flatMap_nil, Nat.mul_zero, Nat.add_zero, and_self]
  | succ count ih =>
    obtain ⟨positive, restCount⟩ := count_succ blockSize_positive exact
    have restCount : count = blockCount (input.drop blockSize).length := by
      simpa only [blockCount, List.length_drop] using restCount
    obtain ⟨shape, length, flatten, extent⟩ := ih _ restCount
    simp only [Internal.storedBlocks, List.splitAt_eq]
    refine ⟨⟨?_, rfl, rfl, rfl, shape⟩, ?_, ?_, ?_⟩
    · rw [List.length_take]
      exact Nat.lt_min.mpr ⟨blockSize_positive, positive⟩
    · rw [List.length_cons, length]
    · rw [List.map_cons, List.flatten_cons, flatten]
      exact List.take_append_drop _ _
    · rw [List.flatMap_cons, List.length_append, storedBlock_length, extent,
        List.length_take, List.length_drop]
      have total := Nat.sub_add_min_cancel input.length blockSize
      rw [Nat.min_comm input.length blockSize] at total
      omega

theorem emit_layout {limits : Limits} {input : ByteArray} {wire : List UInt8}
    (written : emit limits input = .ok wire) :
    ∃ frame : Multi.Frame, wire = frame.bytes ∧
      frame.header = Internal.header input.size ∧ frame.trailer = checksum input.data.toList ∧
      StoredBlocks frame.blocks input.data.toList ∧ frame.blocks.length = blockCount input.size ∧
      (frame.blocks.map Block.payload).flatten = input.data.toList ∧
      (frame.blocks.flatMap Block.bytes).length = input.size + 8 * blockCount input.size ∧
      wire.length = frameSize input.size := by
  let frame := Internal.frame input.size input.data.toList
  have wireEq : wire = frame.bytes := (emit_readback written).canonical
  have length : input.data.toList.length = input.size := by simp [ByteArray.size_data]
  obtain ⟨stored, count, slices, extent⟩ :=
    storedBlocks_exact input.data.toList (blockCount input.size) (by rw [length])
  rw [length] at extent
  refine ⟨frame, wireEq, rfl, rfl, stored, count, slices, extent, ?_⟩
  rw [wireEq]
  simp only [Multi.Frame.bytes, List.length_append]
  rw [show (frame.blocks.flatMap Block.bytes).length = _ from extent]
  simp only [frame, Internal.frame, Internal.header, Header.bytes, Header.descriptor,
    frameSize, checksum, KBytes.length_unpack, magic, endMark, List.length_cons, List.length_nil,
    List.length_append]
  omega

end Silmaril.Proofs.Formats.Compression.Lz4Frame.Multi.Writer
