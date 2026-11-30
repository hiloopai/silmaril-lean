module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Defs
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Thms
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Fallback.Snappy.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.Thms
import Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1

public section

open Silmaril.Numeric.Timestamp (Ticks)

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1

open Silmaril.Relational
open Leaf.Dictionary (CheckedChunk DataPage)

/-- The original snapshot, leaf ordinal and modern footer annotation determine the nullable binding. -/
theorem openLeaf_wire {limits : Snapshot.Limits} {input : Bytes} {ordinal : Nat}
    {selection : Selection} (opened : openLeaf limits input ordinal = .ok selection) :
    let bound := selection.val
    Snapshot.check (Failure := Unit) limits input = .ok bound.snapshot ∧
      bound.ordinal = ordinal ∧ bound.snapshot.metadata.schema[ordinal]? = some bound.binding.leaf ∧
      Timestamp.readMetadata limits.footer ordinal (Leaf.Internal.metadataBytes bound.snapshot) =
        .ok bound.binding ∧ bound.binding.leaf.repetition = some .optional :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.openLeaf_wire opened

/-- The plan comes from an original V1 header and uses its selected encoding. -/
theorem planData_wire {bound : Bound} {frame : Parquet.Page.Frame} {page : DataPage}
    (planned : planData bound frame = .ok page) :
    page.frame = frame ∧ ∃ header, frame.value.kind = .dataV1 header ∧
      Timestamp.Page.parameters bound.binding.leaf bound.levels 7 frame.value = .ok page.params ∧
      Fallback.admits page.params.encoding = true :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.planData_wire planned

/-- Data pages are all references or have a nonempty reference prefix and a PLAIN suffix. -/
theorem checkSequence_wire {data : List DataPage} (checked : checkSequence data = .ok ())
    (tags : ∀ page ∈ data, Fallback.admits page.params.encoding = true) :
    Fallback.Ordered data ∨ ∀ page ∈ data, page.params.encoding = 8 :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.checkSequence_wire checked tags

/-- A successful debit bounds the sum of per-page charges for each resource. -/
theorem checkIndexBudgetWith_sound {charge : DataPage → Nat × Nat} {budget : Hybrid.Limits} {data : List DataPage}
    (checked : checkIndexBudgetWith charge budget data = .ok ()) :
    (data.map (fun page => (charge page).1)).sum ≤ budget.bytes ∧
      (data.map (fun page => (charge page).2)).sum ≤ budget.values :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.checkIndexBudgetWith_sound checked

/-- Successful admission retains the original chunk, offsets, phase order and cumulative bound. -/
theorem checkGroup_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {checked : CheckedChunk}
    (accepted : checkGroup limits leafLimits selection index = .ok checked) :
    let bound := selection.val
    bound.snapshot.groupAt index = some checked.chunk.group ∧
      checked.chunk.group.columns[bound.ordinal - 1]? = some checked.chunk.column ∧
      checked.chunk.column.metadata.codec = 7 ∧
      checked.chunk.span.stop - checked.chunk.span.start ≤ limits.dictionary.maxChunkBytes ∧
      (checked.frames.map (·.value.uncompressedSize)).sum ≤ limits.maxExpandedChunkBytes ∧
      Parquet.Page.readChunk leafLimits.framing bound.snapshot.bytes checked.chunk.span = .ok checked.frames ∧
      Parquet.Page.Chain checked.chunk.span checked.chunk.span.start checked.chunk.span.stop checked.frames ∧
      checked.chunk.column.metadata.dictionaryPageOffset = some (checked.dictionary.header.start : Int) ∧
      checked.data.head?.map (fun page => (page.frame.header.start : Int)) =
        some checked.chunk.column.metadata.dataPageOffset ∧
      readEntries limits leafLimits bound checked.dictionary = .ok checked.entries ∧
      (∀ page ∈ checked.data, planData bound page.frame = .ok page) ∧
      (Fallback.Ordered checked.data ∨ ∀ page ∈ checked.data, page.params.encoding = 8) ∧
      (checked.data.map (·.params.numValues)).sum = checked.chunk.group.numRows.toNat :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.checkGroup_wire accepted

/-- The typed slots preserve the original physical validity and signed words in wire order. -/
theorem readGroup_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection} {index : Nat}
    {slots : Slots selection.val} (read : readGroup limits leafLimits selection index = .ok slots) :
    ∃ checked pages, checkGroup limits leafLimits selection index = .ok checked ∧
      List.Forall₂ (Fallback.Snappy.DataWire limits.dictionary leafLimits selection.val checked.entries.toArray)
        checked.data pages ∧
      slots.map Option.isSome = pages.flatten.map Option.isSome ∧
      slots.map (Option.map Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
      slots.length = checked.chunk.group.numRows.toNat :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.readGroup_wire read

/-- Successful IPC preserves the complete original groups and nullable timestamp descriptor. -/
theorem convert_readback {limits : Limits} {inputLimits : Events.ToIpc.Limits}
    {outputLimits : Arrow.ObservationLimits} {input : Bytes} {ordinal : Nat} {wire : KBytes}
    (written : convert limits inputLimits outputLimits input ordinal = .ok wire) :
    ∃ selection, openLeaf inputLimits.snapshot input ordinal = .ok selection ∧
      let bound := selection.val
      let reference := Events.referenceGroupsWith (readGroup limits inputLimits.leaf selection)
        (List.range bound.snapshot.groupCount)
      reference.2 = .eos ∧ ∃ result, Arrow.TimestampStream.read outputLimits.ipc wire = .ok result ∧
        result.binding = Events.ToIpc.selectedBinding bound ∧
        result.binding.nullable = true ∧
        result.binding.metadata.unit = bound.binding.descriptor.unit.tickUnit ∧
        result.binding.metadata.timezone =
          (if bound.binding.descriptor.isAdjustedToUTC then some "UTC" else none) ∧
        result.batches.map Arrow.TimestampBatch.Writer.tickCounts =
          reference.1.map (List.map (Option.map Ticks.ticks)) :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.convert_readback written

/-- One batch per complete footer group, with the original indexed terminal error on failure. -/
theorem readBound_reference (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) :
    let reference := Events.referenceGroupsWith (readGroup limits leafLimits selection)
      (List.range selection.val.snapshot.groupCount)
    readBound limits leafLimits selection = .ok ⟨Events.schema selection.val,
      ⟨reference.1.map (AlignedColumns.ofRows ∘ Events.rows selection.val), reference.2⟩⟩ :=
  Events.readBoundWith_reference selection.val (readGroup limits leafLimits selection)

end Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1
