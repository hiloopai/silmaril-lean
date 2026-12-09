module

public import Silmaril.Formats.Feather.V2.Mixed.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Complete
import Silmaril.Proofs.Formats.Feather.V2.Lz4Unique
import Silmaril.Proofs.Formats.Feather.V2.ZstdUnique
import Silmaril.Formats.Arrow.Metadata.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Body.Thms

public section

/-! Functionality of the mixed-codec Feather V2 relation: for fixed limits and
input, the table and the per-record codecs are determined. -/

namespace Silmaril.Proofs.Formats.Feather.V2.MixedUnique

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Feather.V2
open Silmaril.Proofs.Formats.Feather.V2.Complete
  (Same columnsWire_same inside_of_fits checkBatch_wf)

/-- An uncompressed record block's rows are determined. -/
theorem plainRecord_unique {limits : ObservationLimits} {input : KBytes} {fields : List Field}
    {block : FileBlock} {rows rows' : List Row}
    (record : _root_.Silmaril.Formats.Feather.V2.RecordWire limits input fields block rows)
    (record' : _root_.Silmaril.Formats.Feather.V2.RecordWire limits input fields block rows') :
    rows = rows' := by
  obtain ⟨size, metadata, body, envelope, metadataRead, bodyExact, _, _, layout, budget, wire⟩ :=
    record
  obtain ⟨size', metadata', body', envelope', metadataRead', bodyExact', _, _, layout', budget',
    wire'⟩ := record'
  have sizes : size = size' := by
    have h := envelope.symm.trans envelope'
    simp only [Except.ok.injEq, Envelope.metadata.injEq] at h
    exact h
  subst sizes
  have metadatas : metadata = metadata' := by
    have h := metadataRead.symm.trans metadataRead'
    simp only [Except.ok.injEq, Message.mk.injEq, MessageHeader.recordBatch.injEq] at h
    exact h.1
  subst metadatas
  have same : Same body body' :=
    ⟨checkBatch_wf budget, checkBatch_wf budget', bodyExact.trans bodyExact'.symm⟩
  obtain ⟨columns, columnsWire, rowsEq⟩ := wire
  have moved : BatchWire ⟨metadata, body', layout'⟩ rows :=
    ⟨columns, columnsWire_same same _ _ _ _ (inside_of_fits layout) columnsWire, rowsEq⟩
  exact Except.ok.inj (((decodeBatch_iff limits _ rows).mpr ⟨budget', moved⟩).symm.trans
    ((decodeBatch_iff limits _ rows').mpr ⟨budget', wire'⟩))

theorem envelope_sizes {limits : Silmaril.Formats.Arrow.Limits} {input : KBytes}
    {offset size size' : Nat}
    (h : readEnvelope limits input offset = .ok (.metadata size))
    (h' : readEnvelope limits input offset = .ok (.metadata size')) : size = size' := by
  have e := h.symm.trans h'
  simp only [Except.ok.injEq, Envelope.metadata.injEq] at e
  exact e

/-- One block admits one codec, and under it, one row observation. -/
theorem blockWire_unique {limits : Mixed.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} {block : FileBlock} {rows rows' : List Row} {codec codec' : BodyCodec}
    (wire : Mixed.BlockWire limits input schemaSize fields block rows codec)
    (wire' : Mixed.BlockWire limits input schemaSize fields block rows' codec') :
    codec = codec' ∧ rows = rows' := by
  cases wire with
  | uncompressed plain =>
    obtain ⟨plain⟩ := plain
    cases wire' with
    | uncompressed plain' =>
      obtain ⟨plain'⟩ := plain'
      exact ⟨rfl, plainRecord_unique plain plain'⟩
    | lz4Frame lz4 =>
      obtain ⟨lz4⟩ := lz4
      have sizes := envelope_sizes plain.envelope lz4.envelope
      have read := plain.metadataRead
      rw [sizes] at read
      exact (BodyCompression.plain_not_lz4 read lz4.metadataRead).elim
    | zstd zstd =>
      obtain ⟨zstd⟩ := zstd
      have sizes := envelope_sizes plain.envelope zstd.envelope
      have read := plain.metadataRead
      rw [sizes] at read
      exact (BodyCompression.plain_not_zstd read zstd.batch.metadataExact).elim
  | lz4Frame lz4 =>
    obtain ⟨lz4⟩ := lz4
    cases wire' with
    | uncompressed plain =>
      obtain ⟨plain⟩ := plain
      have sizes := envelope_sizes plain.envelope lz4.envelope
      have read := plain.metadataRead
      rw [sizes] at read
      exact (BodyCompression.plain_not_lz4 read lz4.metadataRead).elim
    | lz4Frame lz4' =>
      obtain ⟨lz4'⟩ := lz4'
      exact ⟨rfl, Lz4Unique.recordWire_unique lz4 lz4'⟩
    | zstd zstd =>
      obtain ⟨zstd⟩ := zstd
      have sizes := envelope_sizes lz4.envelope zstd.envelope
      have read := lz4.metadataRead
      rw [sizes] at read
      exact (BodyCompression.lz4_not_zstd read zstd.batch.metadataExact).elim
  | zstd zstd =>
    obtain ⟨zstd⟩ := zstd
    cases wire' with
    | uncompressed plain =>
      obtain ⟨plain⟩ := plain
      have sizes := envelope_sizes plain.envelope zstd.envelope
      have read := plain.metadataRead
      rw [sizes] at read
      exact (BodyCompression.plain_not_zstd read zstd.batch.metadataExact).elim
    | lz4Frame lz4 =>
      obtain ⟨lz4⟩ := lz4
      have sizes := envelope_sizes lz4.envelope zstd.envelope
      have read := lz4.metadataRead
      rw [sizes] at read
      exact (BodyCompression.lz4_not_zstd read zstd.batch.metadataExact).elim
    | zstd zstd' =>
      obtain ⟨zstd'⟩ := zstd'
      exact ⟨rfl, ZstdUnique.recordWire_unique zstd zstd'⟩

theorem recordsWire_unique {limits : Mixed.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} :
    ∀ {blocks : List FileBlock} {batches batches' : List (List Row)}
      {codecs codecs' : List BodyCodec},
      Mixed.RecordsWire limits input schemaSize fields blocks batches codecs →
      Mixed.RecordsWire limits input schemaSize fields blocks batches' codecs' →
      batches = batches' ∧ codecs = codecs'
  | _, _, _, _, _, .nil, .nil => ⟨rfl, rfl⟩
  | _, _, _, _, _, .cons block rest, .cons block' rest' => by
    obtain ⟨rfl, rfl⟩ := blockWire_unique block block'
    obtain ⟨rfl, rfl⟩ := recordsWire_unique rest rest'
    exact ⟨rfl, rfl⟩

theorem wholeWire_unique {limits : Mixed.Limits} {input : KBytes} {table table' : AbstractTable}
    {codecs codecs' : List BodyCodec} (wire : Mixed.WholeWire limits input table codecs)
    (wire' : Mixed.WholeWire limits input table' codecs') : table = table' ∧ codecs = codecs' := by
  have spans : wire.span = wire'.span :=
    Except.ok.inj (wire.footerSpan.symm.trans wire'.footerSpan)
  have footers : wire.footer = wire'.footer := by
    have h := wire.footerRead
    rw [spans, wire'.footerRead] at h
    exact (Except.ok.inj h).symm
  have schemas : wire.schema.size = wire'.schema.size :=
    envelope_sizes wire.schema.envelope wire'.schema.envelope
  have records' := wire'.records
  rw [← footers, ← schemas] at records'
  obtain ⟨batches, rfl⟩ := recordsWire_unique wire.records records'
  refine ⟨?_, rfl⟩
  cases table; cases table'
  simp only [AbstractTable.mk.injEq]
  exact ⟨wire.fieldsExact.trans (footers ▸ wire'.fieldsExact.symm), batches⟩

theorem relWith_unique {allowed allowed' : BodyCodec → Bool} {limits : Mixed.Limits}
    {input : KBytes} {table table' : AbstractTable}
    (rel : Mixed.RelWith allowed limits input table)
    (rel' : Mixed.RelWith allowed' limits input table') : table = table' := by
  obtain ⟨codecs, ⟨wire⟩, _⟩ := rel
  obtain ⟨codecs', ⟨wire'⟩, _⟩ := rel'
  exact (wholeWire_unique wire wire').1

end Silmaril.Proofs.Formats.Feather.V2.MixedUnique
