module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Defs
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Thms
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Fallback.Snappy.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.Thms
import Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2

public section

open Silmaril.Numeric.Timestamp (Ticks)

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2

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
  V1.openLeaf_wire opened

/-- The plan retains all fields of the original V2 header, including the resolved flag. -/
theorem planData_wire {bound : Bound} {frame : Parquet.Page.Frame} {page : DataPage}
    (planned : planData bound frame = .ok page) :
    page.frame = frame ∧ ∃ header, frame.value.kind = .dataV2 header ∧
      Fallback.admits header.encoding = true ∧
      page.params = ⟨⟨frame.value.compressedSize, frame.value.uncompressedSize⟩, bound.levels,
        header.numValues, 7, header.encoding, .v2 header.numNulls header.numRows
          header.repetitionBytes header.definitionBytes (some header.isCompressed)⟩ :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.planData_wire planned

/-- The admitted pages fit both independent, chunk-wide index budgets. -/
theorem checkIndexBudget_sound {budget : Hybrid.Limits} {data : List DataPage}
    (checked : checkIndexBudget budget data = .ok ()) :
    (data.map (fun page => (indexCharge page).1)).sum ≤ budget.bytes ∧
      (data.map (fun page => (indexCharge page).2)).sum ≤ budget.values :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.checkIndexBudget_sound checked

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
      V1.readEntries limits.toLimits leafLimits bound checked.dictionary = .ok checked.entries ∧
      (∀ page ∈ checked.data, planData bound page.frame = .ok page) ∧
      (Fallback.Ordered checked.data ∨ ∀ page ∈ checked.data, page.params.encoding = 8) ∧
      ((checked.data.map (fun page => (indexCharge page).1)).sum ≤ limits.indexBudget.bytes ∧
        (checked.data.map (fun page => (indexCharge page).2)).sum ≤ limits.indexBudget.values) ∧
      (checked.data.map (·.params.numValues)).sum = checked.chunk.group.numRows.toNat :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.checkGroup_wire accepted

/-- The original body splits at exactly the raw definition extent, with an empty repetition prefix. -/
theorem body_wire {leafLimits : Leaf.Limits} {bound : Bound} {page : DataPage}
    {status : Parquet.Page.Checksum.Status} {layout : FlatPage.Layout} {prepared : ScalarPage.Prepared}
    (planned : planData bound page.frame = .ok page)
    (verified : Parquet.Page.Checksum.verify leafLimits.page.compressedBytes bound.snapshot.bytes page.frame = .ok status)
    (expandedBound : page.params.sizes.uncompressed ≤ leafLimits.page.uncompressedBytes)
    (wire : ScalarPage.PreparedWire page.params leafLimits.page layout (Leaf.Internal.body bound page.frame) prepared) :
    ∃ header definitions storedValues,
      page.frame.value.kind = .dataV2 header ∧ header.numRows = header.numValues ∧
      BodyWire bound page.frame leafLimits.page header definitions storedValues prepared.scalars.toList ∧
      FlatPage.readMask layout header.numValues leafLimits.page.levels definitions = .ok prepared.mask ∧
      prepared.mask.count true = header.numValues - header.numNulls ∧
      (page.params.encoding = 8 → indexCharge page = (prepared.scalars.length, prepared.mask.count true)) :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.body_wire planned verified expandedBound wire

/-- The original flag selects raw LZ4 expansion or exact literal bytes. -/
theorem BodyWire.suffix_storage {bound : Bound} {frame : Parquet.Page.Frame} {limits : ScalarPage.Limits}
    {header : Parquet.Page.DataV2} {definitions : Bytes} {stored expanded : List UInt8}
    (wire : BodyWire bound frame limits header definitions stored expanded) :
    if header.isCompressed then
      ∃ block : Compression.Lz4Raw.Block,
        Compression.Lz4Raw.Wire stored block ∧ Compression.Lz4Raw.Denotes none [] block expanded
    else stored = expanded := by
  have payload := wire.suffix
  cases flag : header.isCompressed <;> simp only [flag, Bool.false_eq_true, ↓reduceIte] at payload ⊢
  · exact Lz4Raw.exactPayload_v2Literal payload
  · exact (Lz4Raw.exactPayload_lz4Raw payload).2.2

/-- The original definitions and exact flag-selected suffix determine validity and signed words. -/
theorem data_wire {limits : Limits} {leafLimits : Leaf.Limits} {bound : Bound}
    {entries : List Int64} {page : DataPage} {slots : List (Option Int64)}
    (planned : planData bound page.frame = .ok page)
    (decoded : Fallback.Snappy.DataWire limits.dictionary leafLimits bound entries.toArray page slots) :
    ∃ header layout definitions storedValues, ∃ prepared : ScalarPage.Prepared,
      page.frame.value.kind = .dataV2 header ∧ header.numRows = header.numValues ∧
      BodyWire bound page.frame leafLimits.page header definitions storedValues prepared.scalars.toList ∧
      FlatPage.readMask layout header.numValues leafLimits.page.levels definitions = .ok prepared.mask ∧
      prepared.mask.count true = header.numValues - header.numNulls ∧ slots.map Option.isSome = prepared.mask ∧
      ((page.params.encoding = 8 ∧
        indexCharge page = (prepared.scalars.length, prepared.mask.count true) ∧
        ∃ width runs indices, prepared.scalars.toList = width :: runs ∧
          Hybrid.Wire width.toNat (prepared.mask.count true) runs indices ∧
          indices.map (fun index => entries.toArray[index]?) = (slots.filterMap id).map some) ∨
       (page.params.encoding = 0 ∧
        Plain.decodeInt64 (prepared.mask.count true) prepared.scalars = .ok (slots.filterMap id))) :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.data_wire planned decoded

/-- The typed slots preserve the original physical validity and signed words in wire order. -/
theorem readGroup_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection} {index : Nat}
    {slots : Slots selection.val} (read : readGroup limits leafLimits selection index = .ok slots) :
    ∃ checked pages, checkGroup limits leafLimits selection index = .ok checked ∧
      List.Forall₂ (Fallback.Snappy.DataWire limits.dictionary leafLimits selection.val checked.entries.toArray)
        checked.data pages ∧
      slots.map Option.isSome = pages.flatten.map Option.isSome ∧
      slots.map (Option.map Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
      slots.length = checked.chunk.group.numRows.toNat :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.readGroup_wire read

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
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.convert_readback written

/-- One batch per complete footer group, with the original indexed terminal error on failure. -/
theorem readBound_reference (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) :
    let reference := Events.referenceGroupsWith (readGroup limits leafLimits selection)
      (List.range selection.val.snapshot.groupCount)
    readBound limits leafLimits selection = .ok ⟨Events.schema selection.val,
      ⟨reference.1.map (AlignedColumns.ofRows ∘ Events.rows selection.val), reference.2⟩⟩ :=
  Events.readBoundWith_reference selection.val (readGroup limits leafLimits selection)

end Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2
