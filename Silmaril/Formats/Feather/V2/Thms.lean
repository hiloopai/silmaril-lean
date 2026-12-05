module

public import Silmaril.Formats.Feather.V2.Defs
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Body.Thms

@[expose] public section

namespace Silmaril.Formats.Feather.V2

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

theorem WholeWire.footer_blocks_order {limits : ObservationLimits} {input : KBytes}
    {table : AbstractTable} (wire : WholeWire limits input table) :
    List.Pairwise (fun earlier later : FileBlock => earlier.endOffset ≤ later.offset)
      wire.footer.blocks :=
  wire.footerBlocks.block_order

theorem WholeWire.block_ranges {limits : ObservationLimits} {input : KBytes}
    {table : AbstractTable} (wire : WholeWire limits input table)
    {block : FileBlock} (member : block ∈ wire.footer.blocks) :
    16 + wire.schema.size ≤ block.offset ∧ block.offset % 8 = 0 ∧
      8 ≤ block.metadataLength ∧ block.metadataLength % 8 = 0 ∧
      block.bodyLength % 8 = 0 ∧ block.endOffset ≤ wire.span.start :=
  wire.footerBlocks.block_range member

theorem WholeWire.schema_is_embedded {limits : ObservationLimits} {input : KBytes}
    {table : AbstractTable} (wire : WholeWire limits input table) :
    wire.schema.fields = wire.footer.fields := by
  exact wire.schemaMatches.symm

theorem readIndex_witness {limits : Limits} {input : KBytes}
    {index : FileReader.Index input}
    (read : readIndex limits input = .ok index) :
    readFooterSpan limits input = .ok index.span ∧
      readFileFooter limits (input.slice index.span.start index.span.length) = .ok index.footer ∧
      readEnvelope limits input 8 = .ok (.metadata (index.schemaEnd - 16)) ∧
      index.schemaEnd = 16 + (index.schemaEnd - 16) ∧
      (∃ message, readMessage limits (input.slice 16 (index.schemaEnd - 16)) = .ok message ∧
        message.header = .schema index.footer.fields ∧ message.bodyLength = 0 ∧
        readEnvelope limits input (index.span.start - 8) = .ok .eos) := by
  exact FileReader.readIndex_exact read

theorem readIndex_schema_end {limits : Limits} {input : KBytes}
    {index : FileReader.Index input}
    (read : readIndex limits input = .ok index) :
    16 ≤ index.schemaEnd ∧ 16 + (index.schemaEnd - 16) = index.schemaEnd := by
  obtain ⟨_, _, _, hEnd, _⟩ := readIndex_witness read
  exact ⟨by omega, hEnd.symm⟩

theorem readIndex_blocks_start {limits : Limits} {input : KBytes}
    {index : FileReader.Index input}
    (read : readIndex limits input = .ok index) :
    BlocksFit index.span.start (16 + (index.schemaEnd - 16)) index.footer.blocks := by
  have h := (readIndex_schema_end read).2
  simpa [h] using index.fits

private theorem recordWire_of_read {limits : ObservationLimits} {input : KBytes}
    {index : FileReader.Index input} {block : FileBlock}
    (member : block ∈ index.footer.blocks) {frame : BatchFrame index.footer.fields}
    {rows : List Row}
    (blockRead : index.readBlock limits.ipc block member = .ok frame)
    (rowsRead : decodeBatch limits frame = .ok rows) :
    Nonempty (RecordWire limits input index.footer.fields block rows) := by
  obtain ⟨envelope, message, bodyLength, bodyExact⟩ :=
    Index.readBlock_exact index limits.ipc member blockRead
  have decoded := (decodeBatch_iff limits frame rows).mp rowsRead
  have range := index.fits.block_range member
  refine ⟨RecordWire.mk (block.metadataLength - 8) frame.metadata frame.body envelope message
    bodyExact (by omega) bodyLength frame.layout decoded.1 decoded.2⟩

theorem checked_block_wire {limits : ObservationLimits} {input : KBytes}
    {index : FileReader.Index input} {block : FileBlock}
    (member : block ∈ index.footer.blocks) {frame : BatchFrame index.footer.fields}
    {rows : List Row}
    (blockRead : index.readBlock limits.ipc block member = .ok frame)
    (rowsRead : decodeBatch limits frame = .ok rows) :
    Nonempty (RecordWire limits input index.footer.fields block rows) := by
  exact recordWire_of_read member blockRead rowsRead

/- A checked `WholeWire` is the public witness producer boundary. -/
theorem rel_of_checked_wire {limits : ObservationLimits} {input : KBytes}
    {table : AbstractTable} (wire : WholeWire limits input table) :
    Rel limits input table :=
  Rel.intro wire

end Silmaril.Formats.Feather.V2
