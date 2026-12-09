module

public import Silmaril.Formats.Feather.V2.Defs
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Body.Thms
import Batteries.Data.List.Lemmas
import Mathlib.Data.List.Forall2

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

private theorem records_of_attached {limits : ObservationLimits} {input : KBytes}
    (index : FileReader.Index input) :
    ∀ {attached : List {block // block ∈ index.footer.blocks}}
      {frames : List (BatchFrame index.footer.fields)} {rows : List (List Row)},
      List.Forall₂
          (fun block frame => index.readBlock limits.ipc block.val block.property = .ok frame)
          attached frames →
      List.Forall₂ (fun frame row => decodeBatch limits frame = .ok row) frames rows →
      RecordsWire limits input index.footer.fields (attached.map (·.val)) rows
  := by
  intro attached frames rows blocksRead rowsRead
  induction blocksRead generalizing rows with
  | nil =>
      cases rowsRead
      exact .nil
  | @cons block frame attached frames blockRead blocksRead ih =>
      cases rowsRead with
      | @cons _ row frames rows rowRead rowsRead =>
        have head := recordWire_of_read block.property blockRead rowRead
        refine .cons head ?_
        exact ih rowsRead

theorem readRows_sound {limits : ObservationLimits} {input : KBytes}
    {observed : ObservedFile} (read : FileReader.readRows limits input = .ok observed) :
    Rel limits input ⟨observed.fields, observed.batches⟩ := by
  cases indexRead : readIndex limits.ipc input with
  | error error => simp [FileReader.readRows, indexRead, bind, Except.bind] at read
  | ok index =>
    cases framesRead : index.readBatches limits.ipc with
    | error error => simp [FileReader.readRows, indexRead, framesRead, bind, Except.bind] at read
    | ok frames =>
      cases aggregate : Body.checkBudget limits index.footer.fields.length
          (frames.map (·.metadata.rowCount)).sum with
      | error error => simp [FileReader.readRows, indexRead, framesRead, aggregate, bind, Except.bind] at read
      | ok budget =>
        cases rowsRead : frames.mapM (decodeBatch limits) with
        | error error => simp [FileReader.readRows, indexRead, framesRead, aggregate, rowsRead, bind, Except.bind] at read
        | ok rows =>
          simp [FileReader.readRows, indexRead, framesRead, aggregate, rowsRead, bind, Except.bind,
            pure, Except.pure] at read
          have observedEq : observed = ⟨index.footer.fields, rows⟩ := by
            simpa [FileReader.readRows, indexRead, framesRead, aggregate, rowsRead, bind,
              Except.bind, pure, Except.pure] using read.symm
          cases observedEq
          have blocksRead := (List.mapM_eq_ok_iff_forall₂).mp
            (show index.footer.blocks.attach.mapM
                (fun block => index.readBlock limits.ipc block.val block.property) = .ok frames by
              simpa [FileReader.Index.readBatches] using framesRead)
          have decodedRows := (List.mapM_eq_ok_iff_forall₂).mp rowsRead
          have records := records_of_attached index blocksRead decodedRows
          have indexFacts := readIndex_witness indexRead
          rcases indexFacts with
            ⟨spanRead, footerRead, schemaEnvelope, schemaEnd,
              ⟨message, messageRead, header, bodyless, eos⟩⟩
          have blocks : BlocksFit index.span.start (16 + (index.schemaEnd - 16))
              index.footer.blocks := by
            have blocks' := index.fits
            rw [schemaEnd] at blocks'
            exact blocks'
          refine Rel.intro {
            span := index.span
            footer := index.footer
            schema := {
              size := index.schemaEnd - 16
              fields := index.footer.fields
              envelope := schemaEnvelope
              message := ⟨message, messageRead, header, bodyless⟩ }
            footerRead := footerRead
            footerSpan := spanRead
            schemaMatches := by simp
            footerBlocks := blocks
            eos := eos
            records := by simpa using records
            fieldsExact := rfl }

theorem readRows_sound_exact {limits : ObservationLimits} {input : KBytes}
    {observed : ObservedFile} {table : AbstractTable}
    (read : FileReader.readRows limits input = .ok observed)
    (exact : table = ⟨observed.fields, observed.batches⟩) :
    Rel limits input table := by
  rw [exact]
  exact readRows_sound read
          

/- A checked `WholeWire` is the public witness producer boundary. -/
theorem rel_of_checked_wire {limits : ObservationLimits} {input : KBytes}
    {table : AbstractTable} (wire : WholeWire limits input table) :
    Rel limits input table :=
  Rel.intro wire

end Silmaril.Formats.Feather.V2
