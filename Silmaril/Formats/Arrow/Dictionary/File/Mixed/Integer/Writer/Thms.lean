module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer

open Stream.Mixed.Signed (Batch)
open Stream.Mixed.Signed.Writer (RecordColumn)
open File.Writer.Internal (AssemblyOf)

/-- Checked output recovers the planned footer vectors and exact extents. -/
theorem emit_readback {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) : Internal.Readback limits input wire :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer.emit_readback written

/-- The public reader recovers the schema widths, signedness, full bases,
original integer slots and typed batches by footer ordinal and in sequence. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ (plan : AssemblyOf IntegerMixedFileFooter) (index : Index limits wire) (batches : List Batch),
      plan.bytes = wire ∧ readIndex limits wire = .ok index ∧ Internal.LayoutMatches index plan ∧
      index.footer.fields = input.fields ∧ index.bases = input.bases ∧ reference input = some batches ∧
      batches.map (List.map Stream.Mixed.Signed.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      index.observe = ⟨batches, none⟩ ∧ ∀ n, index.readBatchAt n = .ok batches[n]? :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer
