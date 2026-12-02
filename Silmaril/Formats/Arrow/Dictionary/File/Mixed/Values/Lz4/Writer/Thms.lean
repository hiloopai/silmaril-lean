module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer

open Stream.Mixed.Values (Batch)
open Stream.Mixed.Values.Lz4.Writer (Policy)
open Stream.Mixed.Signed.Writer (RecordColumn)
open Values.Writer (Input reference)

/-- Checked output recovers the exact assembled schema, footer vectors,
extents and typed bases from the emitted file. -/
theorem emit_readback {limits : Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) : Internal.Readback limits policy input wire :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer.emit_readback written

/-- Recover original optional slots and reference-expanded batches by
footer ordinal. Each batch has the reader's original-file wire witness,
including its expanded buffers and the distinct null routes. -/
theorem emit_roundtrip {limits : Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) :
    ∃ (plan : Internal.Assembly) (index : Index limits wire) (batches : List Batch),
      plan.bytes = wire ∧ readIndex limits wire = .ok index ∧ Internal.LayoutMatches index plan ∧
      index.footer.compressedBody = true ∧ index.footer.fields = input.fields ∧ index.bases = input.bases ∧
      reference input = some batches ∧
      batches.map (List.map Stream.Mixed.Values.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      index.observe = ⟨batches, none⟩ ∧
      (∀ n, index.readBatchAt n = .ok batches[n]?) ∧
      ∀ (n : Nat) (batch : Batch), batches[n]? = some batch →
        ∃ record, index.records[n]? = some record ∧ index.footer.records[n]? = some record.original.descriptor ∧
          RecordWire index record batch :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer
