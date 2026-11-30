module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required.Defs
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Thms
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.ToIpc.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.Thms
import Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required

public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required

open Silmaril.Relational
open Silmaril.Numeric.Timestamp (Ticks)

/-- The bound leaf is required and carries the modern annotation from the original footer. -/
theorem openLeaf_sound {limits : Snapshot.Limits} {input : Bytes} {ordinal : Nat}
    {selection : Selection} (read : openLeaf limits input ordinal = .ok selection) :
    Leaf.openLeaf limits input ordinal = .ok selection.val ∧
      Snapshot.check (Failure := Unit) limits input = .ok selection.val.snapshot ∧
      selection.val.ordinal = ordinal ∧
      selection.val.snapshot.metadata.schema[ordinal]? = some selection.val.binding.leaf ∧
      Timestamp.readMetadata limits.footer ordinal
        (Leaf.Internal.metadataBytes selection.val.snapshot) = .ok selection.val.binding ∧
      selection.val.binding.leaf.repetition = some .required ∧ selection.val.levels = ⟨0, 0⟩ :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required.openLeaf_sound read

/-- The original frames decode to ordered present signed ticks, with their exact PLAIN payload evidence. -/
theorem readGroup_wire {limits : Leaf.Limits} {selection : Selection} {index : Nat}
    {slots : Leaf.Slots selection.val} (read : readGroup limits selection index = .ok slots) :
    ∃ group pages,
      ScalarDispatch.checkGroupWith limits selection.val (.lz4RawRequiredPlain selection.property)
        index = .ok group ∧
      group.chunk.column.metadata.codec = 7 ∧
      group.chunk.column.metadata.dictionaryPageOffset = none ∧
      group.chunk.column.metadata.indexPageOffset = none ∧
      List.Forall₂ (ScalarDispatch.PlainWire limits.page selection.val 7) group.frames pages ∧
      slots = pages.flatten.map (Option.map selection.val.binding.descriptor.decode) ∧
      slots.map (Option.map Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
      none ∉ slots ∧ slots.length = group.chunk.group.numRows.toNat :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required.readGroup_wire read

/-- Successful IPC retains the original required descriptor and complete groups in footer order. -/
theorem convert_readback {inputLimits : Events.ToIpc.Limits} {outputLimits : Arrow.ObservationLimits}
    {input : Bytes} {ordinal : Nat} {wire : KBytes}
    (written : convert inputLimits outputLimits input ordinal = .ok wire) :
    ∃ selection, openLeaf inputLimits.snapshot input ordinal = .ok selection ∧
      let reference := Events.referenceGroupsWith (readGroup inputLimits.leaf selection)
        (List.range selection.val.snapshot.groupCount)
      reference.2 = .eos ∧ ∃ result, Arrow.TimestampStream.read outputLimits.ipc wire = .ok result ∧
        result.binding = Events.ToIpc.selectedBinding selection.val ∧
        result.binding.nullable = false ∧
        result.binding.metadata.unit = selection.val.binding.descriptor.unit.tickUnit ∧
        result.binding.metadata.timezone =
          (if selection.val.binding.descriptor.isAdjustedToUTC then some "UTC" else none) ∧
        result.batches.map Arrow.TimestampBatch.Writer.tickCounts =
          reference.1.map (List.map (Option.map Ticks.ticks)) :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required.convert_readback written

/-- Events preserve the completed groups and return the first reached group error. -/
theorem readBound_reference (limits : Leaf.Limits) (selection : Selection) :
    let reference := Events.referenceGroupsWith (readGroup limits selection)
      (List.range selection.val.snapshot.groupCount)
    readBound limits selection = .ok ⟨Events.schema selection.val,
      ⟨reference.1.map (AlignedColumns.ofRows ∘ Events.rows selection.val), reference.2⟩⟩ :=
  Events.readBoundWith_reference selection.val (readGroup limits selection)

end Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required
