module

public import Silmaril.Formats.Feather.V2.Mixed.Defs
import Silmaril.Proofs.Formats.Feather.V2.Lz4
import Silmaril.Proofs.Formats.Feather.V2.Zstd
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Body.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V2.Mixed

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Mixed
open Silmaril.Proofs.Formats.Feather.V2.Lz4 (bind_ok)

theorem plainRecord_of_read {limits : ObservationLimits} {input : KBytes}
    {index : Index input} {block : FileBlock} (member : block ∈ index.footer.blocks)
    {rows : List Row} (read : readPlain limits index block member = .ok rows) :
    Nonempty (_root_.Silmaril.Formats.Feather.V2.RecordWire limits input index.footer.fields
      block rows) := by
  simp only [readPlain, bind_ok] at read
  obtain ⟨frame, blockRead, rowsRead⟩ := read
  obtain ⟨envelope, message, bodyLength, bodyExact⟩ :=
    Index.readBlock_exact index limits.ipc member blockRead
  have decoded := (decodeBatch_iff limits frame rows).mp rowsRead
  have range := index.fits.block_range member
  exact ⟨_root_.Silmaril.Formats.Feather.V2.RecordWire.mk (block.metadataLength - 8)
    frame.metadata frame.body envelope message
    bodyExact (by omega) bodyLength frame.layout decoded.1 decoded.2⟩

theorem readRecord_sound {limits : Mixed.Limits} {input : KBytes} {index : Index input}
    {ordinal : Nat} {block : FileBlock} (member : block ∈ index.footer.blocks)
    {rows : List Row} {codec : BodyCodec}
    (read : readRecord limits index ordinal block member = .ok (rows, codec)) :
    BlockWire limits input (index.schemaEnd - 16) index.footer.fields block rows codec := by
  unfold readRecord at read
  split at read
  · rename_i plainRows hPlain
    cases read
    exact .uncompressed (plainRecord_of_read member hPlain)
  split at read
  · rename_i lz4Rows hLz4
    cases read
    exact .lz4Frame (Lz4.readRecord_sound index.span.source hLz4)
  split at read
  · rename_i zstdRows hZstd
    cases read
    exact .zstd (Zstd.readRecord_sound hZstd)
  · contradiction

theorem readRecords_sound {limits : Mixed.Limits} {input : KBytes} {index : Index input} :
    ∀ {ordinal : Nat} {blocks : List {block // block ∈ index.footer.blocks}}
      {batches : List (List Row)} {codecs : List BodyCodec},
      readRecords limits index ordinal blocks = .ok (batches, codecs) →
      RecordsWire limits input (index.schemaEnd - 16) index.footer.fields
        (blocks.map (·.val)) batches codecs := by
  intro ordinal blocks
  induction blocks generalizing ordinal with
  | nil =>
    intro batches codecs read
    simp only [readRecords, Except.ok.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    exact .nil
  | cons block blocks ih =>
    intro batches codecs read
    simp only [readRecords, bind_ok] at read
    obtain ⟨⟨rows, codec⟩, hRecord, ⟨rest, restCodecs⟩, hRest, hResult⟩ := read
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hResult
    obtain ⟨rfl, rfl⟩ := hResult
    exact .cons (readRecord_sound block.property hRecord) (ih hRest)

theorem readFile_sound {limits : Mixed.Limits} {input : KBytes} {table : AbstractTable}
    {codecs : List BodyCodec} (read : readFile limits input = .ok (table, codecs)) :
    Nonempty (WholeWire limits input table codecs) := by
  simp only [readFile, bind_ok, Proofs.Formats.Feather.V2.Lz4.mapError_ok] at read
  obtain ⟨index, hIndex, ⟨batches, found⟩, hRecords, hTable⟩ := read
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hTable
  obtain ⟨rfl, rfl⟩ := hTable
  obtain ⟨hSpan, hFooter, hEnvelope, hEnd, message, hMessage, hHeader, hBodyLength, hEos⟩ :=
    readIndex_exact hIndex
  let schema : SchemaWire limits.observation.ipc input :=
    ⟨index.schemaEnd - 16, index.footer.fields, hEnvelope,
      ⟨message, hMessage, hHeader, hBodyLength⟩⟩
  have fits : BlocksFit index.span.start (16 + schema.size) index.footer.blocks := by
    show BlocksFit index.span.start (16 + (index.schemaEnd - 16)) index.footer.blocks
    rw [← hEnd]; exact index.fits
  have records := readRecords_sound hRecords
  rw [List.attach_map_subtype_val] at records
  exact ⟨⟨index.span, index.footer, schema, hFooter, hSpan, rfl, fits, hEos, records, rfl⟩⟩

/-! ## The homogeneous points inside the mixed relation -/

theorem records_of_plain {limits : Mixed.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} :
    ∀ {blocks : List FileBlock} {batches : List (List Row)},
      _root_.Silmaril.Formats.Feather.V2.RecordsWire limits.observation input fields blocks
        batches →
      RecordsWire limits input schemaSize fields blocks batches
        (List.replicate blocks.length .uncompressed)
  | _, _, .nil => .nil
  | _, _, .cons record rest => .cons (.uncompressed record) (records_of_plain rest)

theorem records_of_lz4 {limits : Mixed.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} :
    ∀ {blocks : List FileBlock} {batches : List (List Row)},
      Lz4.RecordsWire limits.lz4 input fields blocks batches →
      RecordsWire limits input schemaSize fields blocks batches
        (List.replicate blocks.length .lz4Frame)
  | _, _, .nil => .nil
  | _, _, .cons record rest => .cons (.lz4Frame record) (records_of_lz4 rest)

theorem records_of_zstd {limits : Mixed.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} :
    ∀ {blocks : List FileBlock} {batches : List (List Row)},
      Zstd.RecordsWire limits.zstdBatch input schemaSize fields blocks batches →
      RecordsWire limits input schemaSize fields blocks batches
        (List.replicate blocks.length .zstd)
  | _, _, .nil => .nil
  | _, _, .cons record rest => .cons (.zstd record) (records_of_zstd rest)

theorem all_replicate {codec : BodyCodec} {n : Nat} :
    ∀ c ∈ List.replicate n codec, (fun _ => true) c = true := by
  intro _ _; rfl

theorem join_le {limits : Mixed.Limits} {input : KBytes} {table : AbstractTable}
    (join : HomogeneousJoin limits input table) : Mixed.Rel limits input table := by
  unfold HomogeneousJoin _root_.Silmaril.Formats.Feather.V2.Rel Lz4.Rel Zstd.Rel at join
  rcases join with ⟨⟨wire⟩⟩ | ⟨⟨wire⟩⟩ | ⟨⟨wire⟩⟩
  · exact ⟨_, ⟨⟨wire.span, wire.footer, wire.schema, wire.footerRead, wire.footerSpan,
      wire.schemaMatches, wire.footerBlocks, wire.eos, records_of_plain wire.records,
      wire.fieldsExact⟩⟩, all_replicate⟩
  · exact ⟨_, ⟨⟨wire.span, wire.footer, wire.schema, wire.footerRead, wire.footerSpan,
      wire.schemaMatches, wire.footerBlocks, wire.eos, records_of_lz4 wire.records,
      wire.fieldsExact⟩⟩, all_replicate⟩
  · exact ⟨_, ⟨⟨wire.span, wire.footer, wire.schema, wire.footerRead, wire.footerSpan,
      wire.schemaMatches, wire.footerBlocks, wire.eos, records_of_zstd wire.records,
      wire.fieldsExact⟩⟩, all_replicate⟩

/-! ## Uniform codecs give back the homogeneous points -/

theorem plain_of_records {limits : Mixed.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} :
    ∀ {blocks : List FileBlock} {batches : List (List Row)} {codecs : List BodyCodec},
      RecordsWire limits input schemaSize fields blocks batches codecs →
      (∀ codec ∈ codecs, codec = .uncompressed) →
      _root_.Silmaril.Formats.Feather.V2.RecordsWire limits.observation input fields blocks batches
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons block rest, uniform => by
    cases block with
    | uncompressed record =>
      exact .cons record (plain_of_records rest fun c h => uniform c (.tail _ h))
    | lz4Frame _ => exact absurd (uniform _ (.head _)) nofun
    | zstd _ => exact absurd (uniform _ (.head _)) nofun

theorem lz4_of_records {limits : Mixed.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} :
    ∀ {blocks : List FileBlock} {batches : List (List Row)} {codecs : List BodyCodec},
      RecordsWire limits input schemaSize fields blocks batches codecs →
      (∀ codec ∈ codecs, codec = .lz4Frame) →
      Lz4.RecordsWire limits.lz4 input fields blocks batches
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons block rest, uniform => by
    cases block with
    | lz4Frame record =>
      exact .cons record (lz4_of_records rest fun c h => uniform c (.tail _ h))
    | uncompressed _ => exact absurd (uniform _ (.head _)) nofun
    | zstd _ => exact absurd (uniform _ (.head _)) nofun

theorem zstd_of_records {limits : Mixed.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} :
    ∀ {blocks : List FileBlock} {batches : List (List Row)} {codecs : List BodyCodec},
      RecordsWire limits input schemaSize fields blocks batches codecs →
      (∀ codec ∈ codecs, codec = .zstd) →
      Zstd.RecordsWire limits.zstdBatch input schemaSize fields blocks batches
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons block rest, uniform => by
    cases block with
    | zstd record =>
      exact .cons record (zstd_of_records rest fun c h => uniform c (.tail _ h))
    | uncompressed _ => exact absurd (uniform _ (.head _)) nofun
    | lz4Frame _ => exact absurd (uniform _ (.head _)) nofun

theorem plain_of_uniform {limits : Mixed.Limits} {input : KBytes} {table : AbstractTable}
    {codecs : List BodyCodec} (wire : WholeWire limits input table codecs)
    (uniform : ∀ codec ∈ codecs, codec = .uncompressed) :
    _root_.Silmaril.Formats.Feather.V2.Rel limits.observation input table :=
  ⟨⟨wire.span, wire.footer, wire.schema, wire.footerRead, wire.footerSpan, wire.schemaMatches,
    wire.footerBlocks, wire.eos, plain_of_records wire.records uniform, wire.fieldsExact⟩⟩

theorem lz4_of_uniform {limits : Mixed.Limits} {input : KBytes} {table : AbstractTable}
    {codecs : List BodyCodec} (wire : WholeWire limits input table codecs)
    (uniform : ∀ codec ∈ codecs, codec = .lz4Frame) :
    Lz4.Rel limits.lz4 input table :=
  ⟨⟨wire.span, wire.footer, wire.schema, wire.footerRead, wire.footerSpan, wire.schemaMatches,
    wire.footerBlocks, wire.eos, lz4_of_records wire.records uniform, wire.fieldsExact⟩⟩

theorem zstd_of_uniform {limits : Mixed.Limits} {input : KBytes} {table : AbstractTable}
    {codecs : List BodyCodec} (wire : WholeWire limits input table codecs)
    (uniform : ∀ codec ∈ codecs, codec = .zstd) :
    Zstd.Rel limits.zstdBatch input table :=
  ⟨⟨wire.span, wire.footer, wire.schema, wire.footerRead, wire.footerSpan, wire.schemaMatches,
    wire.footerBlocks, wire.eos, zstd_of_records wire.records uniform, wire.fieldsExact⟩⟩

end Silmaril.Proofs.Formats.Feather.V2.Mixed
