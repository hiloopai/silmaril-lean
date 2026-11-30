module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer

open Stream.Mixed.Values (Batch)
open Stream.Mixed.Signed.Writer (RecordColumn)
open File.Writer.Internal (AssemblyOf)

/-- Checked output recovers the assembled footer descriptors and extents. -/
theorem emit_readback {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) : Internal.Readback limits input wire :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer.emit_readback written

/-- The public reader recovers the typed base and append sequence, final
dictionaries, optional indices and exact expansion of each record, both
by footer ordinal and in sequence. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ (plan : AssemblyOf MixedValueFileFooter) (index : Index limits wire) (batches : List Batch),
      plan.bytes = wire ∧ Delta.readIndex limits wire = .ok index ∧ Internal.LayoutMatches index plan ∧
      index.footer.fields = input.fields ∧ index.events = input.events ∧
      index.dictionaries = input.dictionaries ∧ reference input = some batches ∧
      batches.map (List.map Stream.Mixed.Values.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      index.observe = ⟨batches, none⟩ ∧ ∀ n, index.readBatchAt n = .ok batches[n]? :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer
