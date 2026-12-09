module

public import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress.Defs
import Silmaril.Formats.Compression.Lz4Frame.Multi.Thms
import Silmaril.Formats.Compression.Lz4Raw.Run.Thms
import Silmaril.Formats.Compression.Lz4Raw.Thms
import Silmaril.Prelude.Bytes.Digits.Thms

public section

namespace Silmaril.Proofs.Formats.Compression.Lz4Frame.Multi.Writer.Compress

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Lz4Frame
open Silmaril.Formats.Compression.Lz4Frame.Multi.Writer (blockSize blockCount)
open Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress

theorem choose_size (source : List UInt8) :
    (Internal.choose source).block.payload.length = (Internal.choose source).encodedSize ∧
    (Internal.choose source).encodedSize ≤ source.length := by
  have exact (chunk : Internal.Chunk) : chunk.block.payload.length = chunk.encodedSize := by
    cases run : chunk.run with
    | none => simp [Internal.Chunk.block, Internal.Chunk.encodedSize,
        Multi.Writer.Internal.storedBlock, run]
    | some byte => simp [Internal.Chunk.block, Internal.Chunk.encodedSize, run, Lz4Raw.Run.encode_size]
  refine ⟨exact _, ?_⟩
  cases source with
  | nil => exact Nat.le_refl _
  | cons byte tail =>
    simp only [Internal.choose]
    split
    · rename_i selected
      simpa [Internal.Chunk.encodedSize] using Nat.le_of_lt selected.2.1
    · simp [Internal.Chunk.encodedSize]

private theorem chunk_extent (chunk : Internal.Chunk) :
    chunk.block.bytes.length = 8 + chunk.encodedSize := by
  cases run : chunk.run <;>
    simp [Block.bytes, Internal.Chunk.block, Internal.Chunk.encodedSize,
      Multi.Writer.Internal.storedBlock, run, KBytes.length_unpack, checksum, Lz4Raw.Run.encode_size] <;>
    omega

theorem assemble_size (size : Nat) (chunks : List Internal.Chunk) (source : List UInt8) :
    (Internal.assemble size chunks source).bytes.length = Internal.frameSize chunks := by
  have body (chunks : List Internal.Chunk) :
      ((chunks.map Internal.Chunk.block).flatMap Block.bytes).length =
        (chunks.map fun chunk => 8 + chunk.encodedSize).sum := by
    induction chunks with
    | nil => rfl
    | cons chunk chunks ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, chunk_extent, ih, List.sum_cons]
  simp only [Internal.assemble, Multi.Frame.bytes, List.length_append, body]
  simp only [Internal.frameSize, Multi.Writer.Internal.header, Header.bytes, Header.descriptor,
    checksum, KBytes.length_unpack, endMark, magic, List.length_append, List.length_cons, List.length_nil]
  omega

theorem emit_readback {limits : Multi.Writer.Limits} {input : ByteArray} {wire : List UInt8}
    (written : emit limits input = .ok wire) : Readback limits input wire := by
  unfold emit at written
  cases checked : Internal.emitChecked limits input with
  | error => simp [checked, Except.map] at written
  | ok result =>
    simp [checked, Except.map] at written
    exact written ▸ result.property

theorem emitPrepared_readback {limits : Multi.Writer.Limits} {input : ByteArray}
    {plan : Prepared input} {wire : List UInt8}
    (written : emitPrepared limits plan = .ok wire) : Readback limits input wire := by
  unfold emitPrepared at written
  cases checked : Internal.emitPreparedChecked limits input plan with
  | error => simp [checked, Except.map] at written
  | ok result =>
    simp [checked, Except.map] at written
    exact written ▸ result.property

theorem emit_wire {limits : Multi.Writer.Limits} {input : ByteArray} {wire : List UInt8}
    (written : emit limits input = .ok wire) :
    work input.size wire.length ≤ limits.workLimit ∧
    Multi.CountedWire (readerBounds limits input.size wire.length) wire
      (blockCount input.size) input.data.toList := by
  obtain ⟨encoded, charged, accepted⟩ := (emit_readback written).decoded
  have checked := Multi.decodeCounted_sound accepted
  have exact : wire.length = encoded := checked.inputLength
  subst encoded
  exact ⟨charged, checked⟩

theorem block_output {header : Header} {block : Block} {source : List UInt8}
    (checked : BlockWire header block source) : block.Output source := by
  have expands := checked.expands
  by_cases stored : block.stored = true
  · simpa [Block.Output, stored] using (show block.payload = source by
      simpa [Expands, stored] using expands).symm
  · simp only [Expands, stored] at expands
    simp only [Block.Output, stored]
    obtain ⟨raw, wire, output, _, _⟩ := Lz4Raw.decodeBounded_sound expands.2
    exact ⟨raw, wire, output⟩

theorem reconstruct {header : Header} {blocks : List Block} {source : List UInt8}
    (checked : BlocksWire header blocks source) :
    ∃ pieces, List.Forall₂ (fun block piece => BlockWire header block piece ∧ block.Output piece)
      blocks pieces ∧ pieces.flatten = source := by
  induction blocks generalizing source with
  | nil => exact ⟨[], .nil, checked.symm⟩
  | cons block rest ih =>
    obtain ⟨first, tail⟩ := checked
    obtain ⟨pieces, woven, exact⟩ := ih tail
    refine ⟨source.take blockSize :: pieces, .cons ⟨first, block_output first⟩ woven, ?_⟩
    rw [List.flatten_cons, exact, List.take_append_drop]

theorem block_at {header : Header} {blocks : List Block} {source : List UInt8}
    (checked : BlocksWire header blocks source) {ordinal : Nat} {block : Block}
    (selected : blocks[ordinal]? = some block) :
    BlockWire header block ((source.drop (ordinal * blockSize)).take blockSize) ∧
    block.bytes.length = 4 + block.payload.length + (if bit header.flags 4 then 4 else 0) ∧
    ((blocks.flatMap Block.bytes).drop ((blocks.take ordinal).flatMap Block.bytes).length).take
      block.bytes.length = block.bytes := by
  induction blocks generalizing source ordinal with
  | nil => simp at selected
  | cons first rest ih =>
    obtain ⟨head, tail⟩ := checked
    cases ordinal with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
      subst first
      have checkWidth : block.check.length = (if bit header.flags 4 then 4 else 0) := by
        rw [head.valid.2.2.2.2]
        split <;> simp [checksum, KBytes.length_unpack]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Nat.zero_mul, List.drop_zero] using head
      · simp only [Block.bytes, List.length_append, head.valid.1, checkWidth, Nat.add_assoc]
      · simp only [List.take_zero, List.flatMap_nil, List.length_nil, List.drop_zero,
          List.flatMap_cons, List.take_left]
    | succ ordinal =>
      simp only [List.getElem?_cons_succ] at selected
      obtain ⟨read, length, extent⟩ := ih tail selected
      refine ⟨?_, length, ?_⟩
      · simpa only [List.drop_drop, Nat.succ_mul, Nat.add_comm blockSize] using read
      · rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, List.length_append,
          ← List.drop_drop, List.drop_left]
        exact extent

end Silmaril.Proofs.Formats.Compression.Lz4Frame.Multi.Writer.Compress
