module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Defs
import Silmaril.Formats.Parquet.Timestamp.Leaf.ScalarDispatch.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw
open Silmaril.Numeric.Timestamp (Ticks)

theorem openLeaf_sound {limits : Snapshot.Limits} {input : Bytes} {ordinal : Nat}
    {selection : Selection} (read : openLeaf limits input ordinal = .ok selection) :
    Leaf.openLeaf limits input ordinal = .ok selection.val := by
  unfold openLeaf at read
  split at read
  · contradiction
  · rename_i bound opened
    split at read
    · cases read
      exact opened
    · contradiction

theorem readGroupWith_wire {limits : Leaf.Limits} {bound : Leaf.Bound}
    {profile : Leaf.ScalarDispatch.Profile bound} {index : Nat} {slots : Leaf.Slots bound}
    (admission : ∀ {chunk}, profile.selectChunk limits index = .ok chunk →
      chunk.column.metadata.codec = 7 ∧
      Leaf.ChunkEncoding.plain.admitsMetadata chunk.column.metadata chunk.group.numRows = true)
    (read : Leaf.ScalarDispatch.readGroupWith {} limits bound profile index = .ok slots) :
    ∃ group pages,
      Leaf.ScalarDispatch.checkGroupWith limits bound profile index = .ok group ∧
      group.chunk.column.metadata.codec = 7 ∧
      group.chunk.column.metadata.dictionaryPageOffset = none ∧
      group.chunk.column.metadata.indexPageOffset = none ∧
      List.Forall₂ (Leaf.ScalarDispatch.PlainWire limits.page bound 7) group.frames pages ∧
      slots = pages.flatten.map (Option.map bound.binding.descriptor.decode) ∧
      slots.map (Option.map Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
      slots.length = group.chunk.group.numRows.toNat := by
  obtain ⟨group, pages, checked, exactPages, mapped, ticks, count⟩ :=
    Leaf.ScalarDispatch.readGroupWith_wire read
  obtain ⟨lz4, encodings⟩ := admission (Leaf.ScalarDispatch.checkGroupWith_exact checked).1
  have ⟨indexAbsent, permitted, _, dictAbsent⟩ :
      group.chunk.column.metadata.indexPageOffset = none ∧
      (∀ tag ∈ group.chunk.column.metadata.encodings, tag = 0 ∨ tag = 3) ∧
      (group.chunk.group.numRows = 0 ∨ 0 ∈ group.chunk.column.metadata.encodings) ∧
      group.chunk.column.metadata.dictionaryPageOffset = none := by
    simpa [Leaf.ChunkEncoding.plain_admitsMetadata, List.all_eq_true, and_assoc] using encodings
  refine ⟨group, pages, checked, lz4, dictAbsent, indexAbsent, exactPages.imp ?_, mapped, ticks, count⟩
  intro frame raw wire
  obtain ⟨_, encoding, _, advertised, body⟩ := wire
  have allowed := permitted encoding.tag advertised
  cases encoding <;> simp [Leaf.ScalarDispatch.Encoding.tag] at allowed
  simpa [lz4, Leaf.ScalarDispatch.Limits.pageFor] using body

theorem readGroup_wire {limits : Leaf.Limits} {selection : Selection}
    {index : Nat} {slots : Leaf.Slots selection.val}
    (read : readGroup limits selection index = .ok slots) :
    ∃ group pages,
      Leaf.ScalarDispatch.checkGroupWith limits selection.val (.lz4RawPlain selection.property)
        index = .ok group ∧
      group.chunk.column.metadata.codec = 7 ∧
      group.chunk.column.metadata.dictionaryPageOffset = none ∧
      group.chunk.column.metadata.indexPageOffset = none ∧
      List.Forall₂ (Leaf.ScalarDispatch.PlainWire limits.page selection.val 7) group.frames pages ∧
      slots = pages.flatten.map (Option.map selection.val.binding.descriptor.decode) ∧
      slots.map (Option.map Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
      slots.length = group.chunk.group.numRows.toNat := by
  apply readGroupWith_wire (profile := .lz4RawPlain selection.property) ?_ read
  intro chunk selected
  obtain ⟨_, _, _, _, _, codec, encodings, _, _, _⟩ := Leaf.selectLz4RawChunk_sound selected
  exact ⟨codec, encodings⟩

/-- Expose the codec model at the exact compressed extent certified by preparation. -/
theorem exactPayload_lz4Raw {storedSize expandedSize : Nat} {stored expanded : List UInt8}
    (wire : ScalarPage.ExactPayload storedSize expandedSize 7 stored expanded) :
    stored.length = storedSize ∧ expanded.length = expandedSize ∧
      ∃ block : Compression.Lz4Raw.Block,
        Compression.Lz4Raw.Wire stored block ∧ Compression.Lz4Raw.Denotes none [] block expanded := by
  obtain ⟨storedLength, expandedLength, codec, identified, decoded⟩ := wire
  change some Parquet.Payload.Codec.lz4Raw = some codec at identified
  cases identified
  cases decoded with
  | lz4Raw original result => exact ⟨storedLength, expandedLength, _, original, result⟩

theorem exactPayload_v2Literal {storedSize expandedSize : Nat} {stored expanded : List UInt8}
    (wire : ScalarPage.ExactPayload storedSize expandedSize
      (ScalarPage.v2Codec 7 (some false)) stored expanded) : stored = expanded := by
  obtain ⟨_, _, codec, identified, decoded⟩ := wire
  have same : some Parquet.Payload.Codec.uncompressed = some codec := identified
  cases same
  cases decoded
  rfl

end Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw
