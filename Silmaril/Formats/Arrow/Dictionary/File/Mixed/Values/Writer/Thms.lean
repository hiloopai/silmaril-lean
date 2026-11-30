module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Writer

open Stream.Mixed.Values (Batch)
open Stream.Mixed.Signed.Writer (RecordColumn)
open File.Writer.Internal (AssemblyOf)

/-- Checked output recovers the planned footer vectors and exact extents. -/
theorem emit_readback {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) : Internal.Readback limits input wire :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Writer.emit_readback written

/-- The public reader recovers the schema, full typed bases, original
optional indices and their expansions by footer ordinal and in sequence. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ (plan : AssemblyOf MixedValueFileFooter) (index : Index limits wire) (batches : List Batch),
      plan.bytes = wire ∧ readIndex limits wire = .ok index ∧ Internal.LayoutMatches index plan ∧
      index.footer.fields = input.fields ∧ index.bases = input.bases ∧ reference input = some batches ∧
      batches.map (List.map Stream.Mixed.Values.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      index.observe = ⟨batches, none⟩ ∧ ∀ n, index.readBatchAt n = .ok batches[n]? :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Writer
