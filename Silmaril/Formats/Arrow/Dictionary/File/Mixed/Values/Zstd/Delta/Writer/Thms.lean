module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer

open File.Mixed.Values.Zstd.Writer.Internal (Assembly)
open File.Mixed.Values.Delta.Writer (Input reference)
open Stream.Mixed.Values (Batch)
open Stream.Mixed.Values.Zstd.Writer (Policy)
open Stream.Mixed.Signed.Writer (RecordColumn)

/-- Recover the exact assembled footer, extents and reader observations. -/
theorem emit_readback {limits : Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) : Internal.Readback limits policy input wire :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Writer.emit_readback
    (profile := Internal.writerProfile limits) (assemble := Internal.assemble limits policy) written

/-- Read both schemas, original base and delta spans, final typed dictionaries,
and original optional record slots by footer ordinal and in sequence. The
public reader's slot witness relates each optional slot to its expanded
cell, including a live index selecting a null dictionary cell. -/
theorem emit_roundtrip {limits : Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) :
    ∃ (plan : Assembly) (index : Index limits wire) (batches : List Batch),
      plan.bytes = wire ∧ File.Mixed.Values.Zstd.Delta.readIndex limits wire = .ok index ∧
      Internal.LayoutMatches index plan ∧
      index.footer.compressedBody = true ∧ index.footer.fields = input.fields ∧ index.events = input.events ∧
      index.dictionaries = input.dictionaries ∧ Internal.MetadataWire limits input wire plan ∧ Internal.UpdatesWire input index plan ∧
      reference input = some batches ∧
      batches.map (List.map Stream.Mixed.Values.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      index.observe = ⟨batches, none⟩ ∧ (∀ n, index.readBatchAt n = .ok batches[n]?) ∧
      Internal.RecordsWire index plan batches :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Writer.emit_roundtrip
    (profile := Internal.writerProfile limits) (assemble := Internal.assemble limits policy)
    (Zstd.Internal.expand_sound (Delta.Internal.codec limits)) written

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer
