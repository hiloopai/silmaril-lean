module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer

open Stream.Mixed.Values (Batch)
open Stream.Mixed.Values.Zstd.Writer (Policy)
open Stream.Mixed.Signed.Writer (RecordColumn)
open Values.Writer (Input reference)

/-- Checked output recovers the exact assembled schema, footer vectors,
extents and typed bases from the emitted file. -/
theorem emit_readback {limits : Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) : Internal.Readback limits policy input wire :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer.emit_readback written

/-- Recover original optional slots and reference-expanded batches by
footer ordinal. Each batch has the reader's original-file wire witness,
including its expanded buffers and the distinct null routes. -/
theorem emit_roundtrip {limits : Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) :
    ∃ (plan : Internal.Assembly) (index : Index limits wire) (batches : List Batch),
      plan.bytes = wire ∧ readIndex limits wire = .ok index ∧ Internal.LayoutMatches index plan ∧
      index.footer.compressedBody = true ∧ index.footer.fields = input.fields ∧ index.bases = input.bases ∧
      Internal.MetadataWire limits input wire plan ∧ Internal.BasesWire input index plan ∧
      reference input = some batches ∧
      batches.map (List.map Stream.Mixed.Values.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      index.observe = ⟨batches, none⟩ ∧
      (∀ n, index.readBatchAt n = .ok batches[n]?) ∧
      ∀ (n : Nat) (batch : Batch), batches[n]? = some batch →
        ∃ record, index.records[n]? = some record ∧ plan.footer.records[n]? = some record.original.descriptor ∧
          RecordWire index record batch :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer
