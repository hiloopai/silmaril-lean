module

public import Silmaril.Formats.Feather.V2.Mixed.Fixture
import Silmaril.Formats.Feather.V2.Mixed.Thms
-- Kernel evaluation needs the bodies of the private FlatBuffers readers and of
-- `Array.appendList`, which the LZ4 block expander uses.
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Init.Data.Array.Basic

public section

namespace Silmaril.Proofs.Formats.Feather.V2.MixedFixture

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Mixed
open Silmaril.Formats.Feather.V2.Mixed.Fixture

theorem read : readAsExpected (readFile {} mixed) = true := by decide +kernel

theorem span : spanAsExpected (readFooterSpan {} mixed) = true := by decide +kernel

theorem footer : footerAsExpected (readFileFooter {} (mixed.slice 800 232)) = true := by
  decide +kernel

theorem envelope0 : (match readEnvelope {} mixed 184 with
    | .ok (.metadata size) => size == 216 | _ => false) = true := by decide +kernel

theorem envelope1 : (match readEnvelope {} mixed 544 with
    | .ok (.metadata size) => size == 200 | _ => false) = true := by decide +kernel

/-- The ordinary RecordBatch reader rejects record 0: it is compressed. -/
theorem plainRejects0 : isError (readMessage {} (mixed.slice 192 216)) = true := by
  decide +kernel

/-- The LZ4 metadata reader rejects record 1: it has no BodyCompression. -/
theorem lz4Rejects1 :
    isError (BodyCompression.readLz4Metadata {} fields (mixed.slice 552 200)) = true := by
  decide +kernel

/-- The Zstd metadata reader rejects record 0: its codec is LZ4_FRAME. -/
theorem zstdRejects0 :
    isError (BodyCompression.readMetadata {} fields (mixed.slice 192 216)) = true := by
  decide +kernel

/-- The Zstd metadata reader rejects record 1: it has no BodyCompression. -/
theorem zstdRejects1 :
    isError (BodyCompression.readMetadata {} fields (mixed.slice 552 200)) = true := by
  decide +kernel

/-- Any outer witness of the fixture has its span and footer. -/
theorem outer {span' : FooterSpan mixed} {footer' : FileFooter}
    (hSpan : readFooterSpan {} mixed = .ok span')
    (hFooter : readFileFooter {} (mixed.slice span'.start span'.length) = .ok footer') :
    footer'.blocks = blocks ∧ footer'.fields = fields := by
  have s := span
  rw [hSpan] at s
  simp only [spanAsExpected, Bool.and_eq_true, beq_iff_eq] at s
  have f := footer
  rw [← s.1, ← s.2, hFooter] at f
  simpa [footerAsExpected] using f

theorem size0 {size : Nat} (h : readEnvelope {} mixed 184 = .ok (.metadata size)) :
    size = 216 := by
  have e := envelope0
  rw [h] at e
  simpa using e

theorem size1 {size : Nat} (h : readEnvelope {} mixed 544 = .ok (.metadata size)) :
    size = 200 := by
  have e := envelope1
  rw [h] at e
  simpa using e

theorem not_plain (table : AbstractTable) :
    ¬ _root_.Silmaril.Formats.Feather.V2.Rel {} mixed table := by
  rintro ⟨wire⟩
  have ⟨hBlocks, _⟩ := outer wire.footerSpan wire.footerRead
  have records := wire.records
  rw [hBlocks] at records
  generalize table.batches = batches at records
  cases records with
  | cons first _ =>
    obtain ⟨record⟩ := first
    have hSize := size0 record.envelope
    have bad := plainRejects0
    have good := record.metadataRead
    simp only [hSize] at good
    rw [good] at bad
    contradiction

theorem not_lz4 (table : AbstractTable) : ¬ Lz4.Rel ({} : Mixed.Limits).lz4 mixed table := by
  rintro ⟨wire⟩
  have ⟨hBlocks, hFields⟩ := outer wire.footerSpan wire.footerRead
  have records := wire.records
  rw [hBlocks, hFields] at records
  generalize table.batches = batches at records
  cases records with
  | cons _ rest =>
    cases rest with
    | cons second _ =>
      obtain ⟨record⟩ := second
      have hSize := size1 record.envelope
      have bad := lz4Rejects1
      have good := record.metadataRead
      simp only [hSize] at good
      have good : BodyCompression.readLz4Metadata {} fields (mixed.slice 552 200) =
          .ok record.metadata := good
      rw [good] at bad
      contradiction

theorem not_zstd (table : AbstractTable) :
    ¬ Zstd.Rel ({} : Mixed.Limits).zstdBatch mixed table := by
  rintro ⟨wire⟩
  have ⟨hBlocks, hFields⟩ := outer wire.footerSpan wire.footerRead
  have records := wire.records
  rw [hBlocks, hFields] at records
  generalize table.batches = batches at records
  cases records with
  | cons first _ =>
    obtain ⟨record⟩ := first
    have hSize := size0 record.envelope
    have bad := zstdRejects0
    have good := record.batch.metadataExact
    simp only [hSize, record.fieldsExact] at good
    have good : BodyCompression.readMetadata {} fields (mixed.slice 192 216) =
        .ok record.observed.metadata := good
    rw [good] at bad
    contradiction

/-- Every mixed witness of the fixture, for any table, lists `uncompressed` as
the codec of its second block. -/
theorem second_uncompressed {table : AbstractTable} {codecs : List BodyCodec}
    (wire : WholeWire {} mixed table codecs) : codecs[1]? = some .uncompressed := by
  have ⟨hBlocks, hFields⟩ := outer wire.footerSpan wire.footerRead
  have records := wire.records
  rw [hBlocks, hFields] at records
  generalize table.batches = batches at records
  cases records with
  | cons _ rest =>
    cases rest with
    | cons second _ =>
      cases second with
      | uncompressed _ => rfl
      | lz4Frame record =>
        obtain ⟨record⟩ := record
        have hSize := size1 record.envelope
        have bad := lz4Rejects1
        have good := record.metadataRead
        simp only [hSize] at good
        have good : BodyCompression.readLz4Metadata {} fields (mixed.slice 552 200) =
            .ok record.metadata := good
        rw [good] at bad
        contradiction
      | zstd record =>
        obtain ⟨record⟩ := record
        have hSize := size1 record.envelope
        have bad := zstdRejects1
        have good := record.batch.metadataExact
        simp only [hSize, record.fieldsExact] at good
        have good : BodyCompression.readMetadata {} fields (mixed.slice 552 200) =
            .ok record.observed.metadata := good
        rw [good] at bad
        contradiction

/-- A policy admitting the fixture admits `uncompressed`. -/
theorem allowed_uncompressed {allowed : BodyCodec → Bool} {table : AbstractTable}
    (rel : RelWith allowed {} mixed table) : allowed .uncompressed = true := by
  obtain ⟨codecs, ⟨wire⟩, policy⟩ := rel
  exact policy _ (List.mem_of_getElem? (second_uncompressed wire))

end Silmaril.Proofs.Formats.Feather.V2.MixedFixture
