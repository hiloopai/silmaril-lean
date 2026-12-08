module

public import Silmaril.Formats.Feather.V2.Zstd.Complete.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Complete
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Silmaril.Formats.Arrow.BodyCompression.FrameWork.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

/-! Completeness of the Feather V2 BUFFER/ZSTD whole-file reader for
`Zstd.WholeWire`, under the schema and record admission guards that the
relation does not mention. -/

namespace Silmaril.Proofs.Formats.Feather.V2.ZstdComplete

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Feather.V2 (AbstractTable)
open Silmaril.Formats.Feather.V2.Zstd
open Silmaril.Proofs.Formats.Feather.V2.Complete (blocksFit_bound)

theorem readIndex_of_wire {limits : BodyCompression.Limits} {input : KBytes} {table : AbstractTable}
    (wire : WholeWire limits input table) :
    ∃ index : Index input, readIndex limits.observation.ipc input = .ok index ∧
      index.footer = wire.footer ∧ index.schemaEnd = 16 + wire.schema.size := by
  obtain ⟨message, hMessage, hHeader, hBodyLength⟩ := wire.schema.message
  have bound := blocksFit_bound wire.footerBlocks
  refine ⟨⟨wire.span, wire.footer, 16 + wire.schema.size, wire.footerBlocks⟩, ?_, rfl, rfl⟩
  simp only [readIndex, bind, Except.bind, wire.footerSpan, wire.footerRead, wire.schema.envelope,
    hMessage, hHeader, hBodyLength, wire.schemaMatches, wire.eos]
  rw [ite_eq_right (by omega)]
  simp [wire.footerBlocks, pure, Except.pure]

private theorem ensure_true {condition : Prop} [Decidable condition] {error : RecordError}
    (holds : condition) : ensure condition error = .ok () := by
  simp [ensure, holds]

/-- A record of the relation is read with the same rows, under the schema and
record admission guards. -/
theorem readRecord_complete {limits : BodyCompression.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} {block : FileBlock} {rows : List Row}
    (schema : SchemaAdmitted limits input schemaSize)
    (record : RecordWire limits input schemaSize fields block rows)
    (admitted : RecordAdmitted limits input block record.metadataSize record.observed) :
    readRecord limits input schemaSize fields block = .ok rows := by
  obtain ⟨out, batchOk, fieldsEq, metadataEq, _, _, columnsEq⟩ :=
    BodyCompression.readBatch_complete record.batch schema.compact admitted.compactRecord
      admitted.compactBody schema.names admitted.perBuffer admitted.compressed
      admitted.frameWork
  have size : metadataSize limits.observation.ipc input block.offset =
      .ok record.metadataSize := by
    simp [metadataSize, record.envelope]
  have fieldsOk : out.fields = fields := fieldsEq.trans record.fieldsExact
  simp only [readRecord, size, bind, Except.bind, ensure_true record.metadataLength,
    ensure_true record.bodyInside, batchOk, Except.mapError, ensure_true fieldsOk, pure,
    Except.pure, record.rowsExact, metadataEq, columnsEq]

theorem readRecords_complete {limits : BodyCompression.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} (schema : SchemaAdmitted limits input schemaSize)
    (inside : FileBlock → Prop)
    (admitted : ∀ block, inside block → ∀ rows
      (record : RecordWire limits input schemaSize fields block rows),
      RecordAdmitted limits input block record.metadataSize record.observed) :
    ∀ {blocks : List FileBlock} {batches : List (List Row)} (ordinal : Nat),
      (∀ block ∈ blocks, inside block) →
      RecordsWire limits input schemaSize fields blocks batches →
      readRecords limits input schemaSize fields ordinal blocks = .ok batches
  | _, _, _, _, .nil => rfl
  | block :: blocks, rows :: batches, ordinal, members, .cons ⟨record⟩ rest => by
    have member := members block List.mem_cons_self
    have head := readRecord_complete schema record (admitted block member rows record)
    have tail := readRecords_complete schema inside admitted (ordinal + 1)
      (fun b m => members b (List.mem_cons_of_mem _ m)) rest
    simp only [readRecords, head, tail, Except.mapError, bind, Except.bind, pure,
      Except.pure]

/-- Completeness of the BUFFER/ZSTD file reader: every witness of the relation
is read with exactly its table, under the schema guards and the guards of
every record witness. -/
theorem readFile_complete {limits : BodyCompression.Limits} {input : KBytes} {table : AbstractTable}
    (wire : WholeWire limits input table)
    (schema : SchemaAdmitted limits input wire.schema.size)
    (admitted : ∀ block ∈ wire.footer.blocks, ∀ rows
      (record : RecordWire limits input wire.schema.size wire.footer.fields block rows),
      RecordAdmitted limits input block record.metadataSize record.observed) :
    readFile limits input = .ok table := by
  obtain ⟨index, hIndex, hFooter, hEnd⟩ := readIndex_of_wire wire
  have schemaSize : index.schemaEnd - 16 = wire.schema.size := by omega
  have records := readRecords_complete (limits := limits) (fields := wire.footer.fields)
    schema (· ∈ wire.footer.blocks) admitted 0 (fun _ m => m) wire.records
  simp only [readFile, hIndex, Except.mapError, bind, Except.bind, hFooter, schemaSize,
    records, pure, Except.pure]
  rw [← wire.fieldsExact]

/-! ## The declarative schema-name bound -/

/-- For any record witness, the computed schema admission is the declarative
one over the file's fields. -/
theorem schemaAdmitted_iff {limits : BodyCompression.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} {block : FileBlock} {rows : List Row}
    (record : RecordWire limits input schemaSize fields block rows) :
    SchemaAdmitted limits input schemaSize ↔ SchemaFits limits input schemaSize fields := by
  have names := BodyCompression.BatchWire.names_iff record.batch
  rw [record.fieldsExact] at names
  constructor
  · rintro ⟨compact, charged⟩
    exact ⟨compact, names.1 charged⟩
  · rintro ⟨compact, fits⟩
    exact ⟨compact, names.2 fits⟩

private theorem records_mem {limits : BodyCompression.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} :
    ∀ {blocks : List FileBlock} {batches : List (List Row)},
      RecordsWire limits input schemaSize fields blocks batches →
      ∀ {block : FileBlock}, block ∈ blocks →
        ∃ rows, Nonempty (RecordWire limits input schemaSize fields block rows)
  | _, _, .nil, _, member => by cases member
  | _, _, .cons head rest, _, member => by
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, head⟩
    · exact records_mem rest member

private theorem records_nil {limits : BodyCompression.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} {batches : List (List Row)}
    (wire : RecordsWire limits input schemaSize fields [] batches) : batches = [] := by
  cases wire; rfl

/-- `readFile_complete` with the declarative schema guards. A file with no
records needs no schema guard: its reader never reads the Schema bytes. -/
theorem readFile_complete_of_fits {limits : BodyCompression.Limits} {input : KBytes}
    {table : AbstractTable} (wire : WholeWire limits input table)
    (schema : SchemaFits limits input wire.schema.size wire.footer.fields)
    (admitted : ∀ block ∈ wire.footer.blocks, ∀ rows
      (record : RecordWire limits input wire.schema.size wire.footer.fields block rows),
      RecordAdmitted limits input block record.metadataSize record.observed) :
    readFile limits input = .ok table := by
  cases blocks : wire.footer.blocks with
  | cons block rest =>
    obtain ⟨rows, ⟨record⟩⟩ := records_mem wire.records (block := block)
      (by rw [blocks]; exact List.mem_cons_self)
    exact readFile_complete wire ((schemaAdmitted_iff record).2 schema) admitted
  | nil =>
    obtain ⟨index, hIndex, hFooter, _⟩ := readIndex_of_wire wire
    have records := wire.records
    rw [blocks] at records
    have batches := records_nil records
    simp only [readFile, hIndex, Except.mapError, bind, Except.bind, hFooter, blocks, readRecords,
      pure, Except.pure]
    rw [← wire.fieldsExact, ← batches]

/-! ## The declarative frame-work fit -/

/-- For any record witness, the computed record admission is the declarative
one. -/
theorem recordAdmitted_iff {limits : BodyCompression.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} {block : FileBlock} {rows : List Row}
    (record : RecordWire limits input schemaSize fields block rows) :
    RecordAdmitted limits input block record.metadataSize record.observed ↔
      RecordFits limits input block record.metadataSize record.observed := by
  have frame := BodyCompression.frameWork_iff record.batch.buffersWire
  constructor
  · rintro ⟨compactRecord, compactBody, perBuffer, compressed, work⟩
    exact ⟨compactRecord, compactBody, perBuffer, compressed, frame.1 work⟩
  · rintro ⟨compactRecord, compactBody, perBuffer, compressed, fits⟩
    exact ⟨compactRecord, compactBody, perBuffer, compressed, frame.2 fits⟩

/-- Whole-file completeness with every admission premise declarative: the
schema rope guard and name bound, and for every record witness the rope
guards, the byte budgets and the frame-work fit. -/
theorem readFile_complete_of_charge {limits : BodyCompression.Limits} {input : KBytes}
    {table : AbstractTable} (wire : WholeWire limits input table)
    (schema : SchemaFits limits input wire.schema.size wire.footer.fields)
    (admitted : ∀ block ∈ wire.footer.blocks, ∀ rows
      (record : RecordWire limits input wire.schema.size wire.footer.fields block rows),
      RecordFits limits input block record.metadataSize record.observed) :
    readFile limits input = .ok table :=
  readFile_complete_of_fits wire schema fun block member rows record =>
    (recordAdmitted_iff record).2 (admitted block member rows record)

end Silmaril.Proofs.Formats.Feather.V2.ZstdComplete
