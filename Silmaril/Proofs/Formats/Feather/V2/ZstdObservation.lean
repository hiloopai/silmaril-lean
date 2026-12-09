module

public import Silmaril.Formats.Feather.V2.Zstd.Fixture
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Silmaril.Prelude.Bytes.Thms
-- Kernel evaluation needs the bodies of the private FlatBuffers readers, of
-- `Array.appendList`, and of the Repeat-mode sequence table resolver.
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Init.Data.Array.Basic
import all Silmaril.Formats.Compression.Zstd.SequenceTables.Repeat.Defs

@[expose] public section

/-! An explicit `Zstd.WholeWire` for the pinned PyArrow Zstd fixture. Each
component comes from a kernel-evaluated reader step and that step's
soundness theorem. The Schema name-byte preflight inside
`BodyCompression.readBatch` is not evaluated: `BatchWire` does not mention it. -/

namespace Silmaril.Proofs.Formats.Feather.V2.ZstdObservation

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Zstd
open Silmaril.Formats.Feather.V2.Zstd.Fixture

def body : KBytes := feather.slice 416 144

def wires : List Buffer := [⟨0, 18⟩, ⟨24, 33⟩, ⟨64, 18⟩, ⟨88, 32⟩, ⟨120, 22⟩]

def metadata : BodyCompression.Metadata := ⟨⟨4, [⟨4, 1⟩, ⟨4, 1⟩], wires⟩, 144⟩

def rows : List Row := [
  [some (.int32 1), some (.utf8 "one")],
  [none, some (.utf8 "")],
  [some (.int32 (-7)), none],
  [some (.int32 2147483647), some (.utf8 "é")]]

theorem index :
    (match FileReader.readIndex {} feather with
      | .ok index => decide (index.schemaEnd = 184 ∧ index.footer.blocks = [⟨184, 232, 144⟩] ∧
          index.footer.fields = expected.fields)
      | .error _ => false) = true := by
  decide +kernel

theorem envelope : (match readEnvelope {} feather 184 with
    | .ok (.metadata size) => size == 224 | _ => false) = true := by
  decide +kernel

theorem schema : (match BodyCompression.readSchema {} (feather.slice 16 168) with
    | .ok fields => decide (fields = expected.fields) | .error _ => false) = true := by
  decide +kernel

theorem record : (match BodyCompression.readMetadata {} expected.fields (feather.slice 192 224) with
    | .ok found => decide (found = metadata) | .error _ => false) = true := by
  decide +kernel

theorem bodyFacts : body.wf = true ∧ body.len = 144 ∧ 184 + 232 + 144 ≤ feather.len ∧
    metadata.batch.Fits expected.fields body.len ∧ BuffersFit body.len 0 wires := by
  decide +kernel

theorem budget : Body.checkBudget ({} : ObservationLimits) expected.fields.length 4 = .ok () := by
  rfl

/-- Every descriptor expands, including the compressed block of descriptor 3,
and the typed columns transpose to the expected rows. -/
theorem decoded :
    (match BodyCompression.Internal.prepareBuffers {} body wires with
      | .ok prepared =>
        match BodyCompression.Internal.expandBuffers {} body 0 prepared.plans with
        | .ok buffers =>
          match BodyCompression.Internal.readColumnsUsing BodyCompression.ExpandedBuffer.bytes 0
              expected.fields metadata.batch.nodes buffers with
          | .ok columns => decide (Body.rowsOfColumns 4 columns = rows)
          | .error _ => false
        | .error _ => false
      | .error _ => false) = true := by
  decide +kernel

theorem batches : expected.batches = [rows] := rfl

theorem recordWire : Nonempty (RecordWire {} feather 168 expected.fields ⟨184, 232, 144⟩ rows) := by
  have hEnv : readEnvelope {} feather 184 = .ok (.metadata 224) := by
    have e := envelope
    split at e
    · rename_i size h
      simp only [beq_iff_eq] at e
      rw [h, e]
    · exact absurd e Bool.false_ne_true
  have hSchema : BodyCompression.readSchema {} (feather.slice 16 168) = .ok expected.fields := by
    have e := schema
    split at e
    · rename_i fields h
      simp only [decide_eq_true_eq] at e
      rw [h, e]
    · exact absurd e Bool.false_ne_true
  have hRecord : BodyCompression.readMetadata {} expected.fields (feather.slice 192 224) =
      .ok metadata := by
    have e := record
    split at e
    · rename_i found h
      simp only [decide_eq_true_eq] at e
      rw [h, e]
    · exact absurd e Bool.false_ne_true
  obtain ⟨hWf, hLen, hInside, hLayout, hFit⟩ := bodyFacts
  have e := decoded
  split at e
  · rename_i prepared hPrepared
    split at e
    · rename_i buffers hBuffers
      split at e
      · rename_i columns hColumns
        simp only [decide_eq_true_eq] at e
        have expanded := (BodyCompression.Internal.expandPrepared_sound hWf hFit hPrepared
          hBuffers).1
        have batch : BodyCompression.BatchWire {} (feather.slice 16 168) (feather.slice 192 224)
            (feather.slice (184 + 232) 144) ⟨expected.fields, metadata, buffers, columns⟩ :=
          { schemaExact := hSchema
            metadataExact := hRecord
            bodySource := hWf
            bodyExtent := hLen.symm
            bodyAligned := by rw [KBytes.len_slice]
            bodyBound := by rw [KBytes.len_slice]; decide
            layout := hLayout
            observationBudget := budget
            descriptorsExact := expanded.descriptors
            exact := expanded.exact
            expandedBound := expanded.expandedBound
            columnsExact := BodyCompression.Internal.readColumnsUsing_sound hColumns }
        exact ⟨⟨224, ⟨expected.fields, metadata, buffers, columns⟩, hEnv, rfl, hInside, batch, rfl,
          e.symm⟩⟩
      · exact absurd e Bool.false_ne_true
    · exact absurd e Bool.false_ne_true
  · exact absurd e Bool.false_ne_true

/-- The pinned Zstd fixture is in the BUFFER/ZSTD whole-file relation with the
exact expected ordered fields, batch and cells. -/
theorem rel : Zstd.Rel {} feather expected := by
  have hIdx := index
  split at hIdx
  · rename_i idx hRead
    simp only [decide_eq_true_eq] at hIdx
    obtain ⟨hEnd, hBlocks, hFields⟩ := hIdx
    obtain ⟨hSpan, hFooter, hEnvelope, hEnd', message, hMessage, hHeader, hBodyLength, hEos⟩ :=
      readIndex_exact hRead
    let schemaWire : SchemaWire ({} : Zstd.Limits).observation.ipc feather :=
      ⟨idx.schemaEnd - 16, idx.footer.fields, hEnvelope, ⟨message, hMessage, hHeader, hBodyLength⟩⟩
    have fits : BlocksFit idx.span.start (16 + schemaWire.size) idx.footer.blocks := by
      show BlocksFit idx.span.start (16 + (idx.schemaEnd - 16)) idx.footer.blocks
      rw [← hEnd']; exact idx.fits
    have size : schemaWire.size = 168 := by
      show idx.schemaEnd - 16 = 168
      rw [hEnd]
    have records : RecordsWire {} feather schemaWire.size idx.footer.fields idx.footer.blocks
        expected.batches := by
      rw [size, hBlocks, hFields, batches]
      exact .cons recordWire .nil
    exact ⟨⟨idx.span, idx.footer, schemaWire, hFooter, hSpan, rfl, fits, hEos, records,
      hFields.symm⟩⟩
  · exact absurd hIdx Bool.false_ne_true

end Silmaril.Proofs.Formats.Feather.V2.ZstdObservation
