module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.Defs
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required.Thms
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Fallback.Snappy.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.Thms
import Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required

public section

open Silmaril.Numeric.Timestamp (Ticks)

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required

open Silmaril.Relational
open Leaf.Dictionary (CheckedChunk DataPage)

/-- The required binder retains the exact original footer, ordinal and modern annotation. -/
theorem openLeaf_wire {limits : Snapshot.Limits} {input : Bytes} {ordinal : Nat}
    {selection : Selection} (read : openLeaf limits input ordinal = .ok selection) :
    Leaf.openLeaf limits input ordinal = .ok selection.val ∧
      Snapshot.check (Failure := Unit) limits input = .ok selection.val.snapshot ∧
      selection.val.ordinal = ordinal ∧
      selection.val.snapshot.metadata.schema[ordinal]? = some selection.val.binding.leaf ∧
      Timestamp.readMetadata limits.footer ordinal
        (Leaf.Internal.metadataBytes selection.val.snapshot) = .ok selection.val.binding ∧
      selection.val.binding.leaf.repetition = some .required ∧ selection.val.levels = ⟨0, 0⟩ :=
  Lz4Raw.Required.openLeaf_sound read

/-- The V1 plan retains the original frame and checks both zero level widths and both RLE level tags. -/
theorem planData_wire {bound : Bound} {frame : Parquet.Page.Frame} {page : DataPage}
    (planned : planData bound frame = .ok page) :
    page.frame = frame ∧
      Timestamp.Page.parameters bound.binding.leaf bound.levels 7 frame.value = .ok page.params ∧
      page.params.schema = ⟨0, 0⟩ ∧ page.params.version = .v1 3 3 ∧
      Fallback.admits page.params.encoding = true :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.planData_wire planned

/-- Shared required dictionary admission with a page-version-specific planner. -/
theorem checkGroupUsing_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {checked : CheckedChunk}
    {plan : Parquet.Page.Frame → Except Leaf.DictionaryPageError DataPage}
    (keepsFrame : ∀ {frame page}, plan frame = .ok page → page.frame = frame)
    (admits : ∀ {frame page}, plan frame = .ok page → Fallback.admits page.params.encoding = true)
    (accepted : checkGroupUsing limits leafLimits selection index plan = .ok checked) :
    let bound := selection.val
    bound.snapshot.groupAt index = some checked.chunk.group ∧
      checked.chunk.group.columns[bound.ordinal - 1]? = some checked.chunk.column ∧
      checked.chunk.column.metadata.codec = 7 ∧
      checked.chunk.column.metadata.numValues = checked.chunk.group.numRows ∧
      checked.chunk.span.stop - checked.chunk.span.start ≤ limits.dictionary.maxChunkBytes ∧
      (checked.frames.map (·.value.uncompressedSize)).sum ≤ limits.maxExpandedChunkBytes ∧
      Parquet.Page.readChunk leafLimits.framing bound.snapshot.bytes checked.chunk.span = .ok checked.frames ∧
      Parquet.Page.Chain checked.chunk.span checked.chunk.span.start checked.chunk.span.stop checked.frames ∧
      checked.chunk.column.metadata.dictionaryPageOffset = some (checked.dictionary.header.start : Int) ∧
      checked.data.head?.map (fun page => (page.frame.header.start : Int)) =
        some checked.chunk.column.metadata.dataPageOffset ∧
      V1.readEntries limits.toLimits leafLimits bound checked.dictionary = .ok checked.entries ∧
      (∀ page ∈ checked.data, plan page.frame = .ok page) ∧
      (Fallback.Ordered checked.data ∨ ∀ page ∈ checked.data, page.params.encoding = 8) ∧
      ((checked.data.map (fun page => (indexCharge page).1)).sum ≤ limits.indexBudget.bytes ∧
        (checked.data.map (fun page => (indexCharge page).2)).sum ≤ limits.indexBudget.values) ∧
      (checked.data.map (·.params.numValues)).sum = checked.chunk.group.numRows.toNat :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.checkGroupUsing_wire keepsFrame admits accepted

/-- Admission ties the original selected column to its exact frame chain, row counts and budgets. -/
theorem checkGroup_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {checked : CheckedChunk}
    (accepted : checkGroup limits leafLimits selection index = .ok checked) :
    let bound := selection.val
    bound.snapshot.groupAt index = some checked.chunk.group ∧
      checked.chunk.group.columns[bound.ordinal - 1]? = some checked.chunk.column ∧
      checked.chunk.column.metadata.codec = 7 ∧
      checked.chunk.column.metadata.numValues = checked.chunk.group.numRows ∧
      checked.chunk.span.stop - checked.chunk.span.start ≤ limits.dictionary.maxChunkBytes ∧
      (checked.frames.map (·.value.uncompressedSize)).sum ≤ limits.maxExpandedChunkBytes ∧
      Parquet.Page.readChunk leafLimits.framing bound.snapshot.bytes checked.chunk.span = .ok checked.frames ∧
      Parquet.Page.Chain checked.chunk.span checked.chunk.span.start checked.chunk.span.stop checked.frames ∧
      checked.chunk.column.metadata.dictionaryPageOffset = some (checked.dictionary.header.start : Int) ∧
      checked.data.head?.map (fun page => (page.frame.header.start : Int)) =
        some checked.chunk.column.metadata.dataPageOffset ∧
      Leaf.Lz4Raw.Dictionary.V1.readEntries limits.toLimits leafLimits bound checked.dictionary = .ok checked.entries ∧
      (∀ page ∈ checked.data, planData bound page.frame = .ok page) ∧
      (Fallback.Ordered checked.data ∨ ∀ page ∈ checked.data, page.params.encoding = 8) ∧
      ((checked.data.map (fun page => (indexCharge page).1)).sum ≤ limits.indexBudget.bytes ∧
        (checked.data.map (fun page => (indexCharge page).2)).sum ≤ limits.indexBudget.values) ∧
      (checked.data.map (·.params.numValues)).sum = checked.chunk.group.numRows.toNat :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.checkGroup_wire accepted

/-- After the stored CRC check, the entire expanded body supplies exactly the required reference or PLAIN slots. -/
theorem page_wire {limits : Limits} {leafLimits : Leaf.Limits} {bound : Bound}
    {entries : Array Int64} {page : DataPage} {slots : List (Option Int64)}
    (planned : planData bound page.frame = .ok page)
    (decoded : Fallback.Snappy.DataWire limits.dictionary leafLimits bound entries page slots) :
    ∃ (status : Parquet.Page.Checksum.Status) (prepared : ScalarPage.Prepared),
      Parquet.Page.Checksum.verify leafLimits.page.compressedBytes bound.snapshot.bytes page.frame = .ok status ∧
      page.params.sizes.uncompressed ≤ leafLimits.page.uncompressedBytes ∧
      ScalarPage.ExactPayload page.frame.value.compressedSize page.frame.value.uncompressedSize 7
        (Leaf.Internal.body bound page.frame).toList prepared.scalars.toList ∧
      slots.map Option.isSome = List.replicate page.params.numValues true ∧
      ((page.params.encoding = 8 ∧ indexCharge page = (prepared.scalars.length, slots.length) ∧
        ∃ indices, DictionaryIndex.readIndices limits.dictionary.indices slots.length prepared.scalars = .ok indices ∧
          indices.map (fun index => entries[index]?) = (slots.filterMap id).map some) ∨
       (page.params.encoding = 0 ∧ Plain.decodeInt64 slots.length prepared.scalars = .ok (slots.filterMap id))) :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.page_wire planned decoded

/-- Shared required group readback from exact page tags, counts and present masks. -/
theorem readGroupUsing_wire {limits : Limits} {leafLimits : Leaf.Limits} {bound : Bound}
    {admission : Except Leaf.Error CheckedChunk} {slots : Slots bound}
    (tags : ∀ {checked}, admission = .ok checked →
      ∀ page ∈ checked.data, page.params.encoding = 8 ∨ page.params.encoding = 0)
    (rows : ∀ {checked}, admission = .ok checked →
      (checked.data.map (·.params.numValues)).sum = checked.chunk.group.numRows.toNat)
    (masks : ∀ {checked}, admission = .ok checked → ∀ page ∈ checked.data, ∀ {words},
      Fallback.Snappy.DataWire limits.dictionary leafLimits bound checked.entries.toArray page words →
      words.map Option.isSome = List.replicate page.params.numValues true)
    (read : Fallback.Snappy.readGroupUsing limits.dictionary leafLimits bound admission = .ok slots) :
    ∃ checked pages, admission = .ok checked ∧
      List.Forall₂ (Fallback.Snappy.DataWire limits.dictionary leafLimits bound checked.entries.toArray)
        checked.data pages ∧
      slots.map (Option.map Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
      none ∉ slots ∧ slots.length = checked.chunk.group.numRows.toNat :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.readGroupUsing_wire tags rows masks read

/-- Group output preserves all signed ticks in original page order with no missing slots. -/
theorem readGroup_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection} {index : Nat}
    {slots : Slots selection.val} (read : readGroup limits leafLimits selection index = .ok slots) :
    ∃ checked pages, checkGroup limits leafLimits selection index = .ok checked ∧
      List.Forall₂ (Fallback.Snappy.DataWire limits.dictionary leafLimits selection.val checked.entries.toArray)
        checked.data pages ∧
      slots.map (Option.map Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
      none ∉ slots ∧ slots.length = checked.chunk.group.numRows.toNat :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.readGroup_wire read

/-- Arrow IPC readback preserves the required descriptor and one batch per original group. -/
theorem convert_readback {limits : Limits} {inputLimits : Events.ToIpc.Limits}
    {outputLimits : Arrow.ObservationLimits} {input : Bytes} {ordinal : Nat} {wire : KBytes}
    (written : convert limits inputLimits outputLimits input ordinal = .ok wire) :
    ∃ selection, openLeaf inputLimits.snapshot input ordinal = .ok selection ∧
      let bound := selection.val
      let reference := Events.referenceGroupsWith (readGroup limits inputLimits.leaf selection)
        (List.range bound.snapshot.groupCount)
      reference.2 = .eos ∧ ∃ result, Arrow.TimestampStream.read outputLimits.ipc wire = .ok result ∧
        result.binding = Events.ToIpc.selectedBinding bound ∧
        result.binding.nullable = false ∧
        result.binding.metadata.unit = bound.binding.descriptor.unit.tickUnit ∧
        result.binding.metadata.timezone =
          (if bound.binding.descriptor.isAdjustedToUTC then some "UTC" else none) ∧
        result.batches.map Arrow.TimestampBatch.Writer.tickCounts =
          reference.1.map (List.map (Option.map Ticks.ticks)) :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.convert_readback written

/-- Events retain one batch per complete original group and the first indexed group error. -/
theorem readBound_reference (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) :
    let reference := Events.referenceGroupsWith (readGroup limits leafLimits selection)
      (List.range selection.val.snapshot.groupCount)
    readBound limits leafLimits selection = .ok ⟨Events.schema selection.val,
      ⟨reference.1.map (AlignedColumns.ofRows ∘ Events.rows selection.val), reference.2⟩⟩ :=
  Events.readBoundWith_reference selection.val (readGroup limits leafLimits selection)

/-- The first reached data decode failure retains the original page ordinal and offset. -/
theorem readGroup_first_page_error {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index ordinal : Nat} {checked : CheckedChunk} {page : DataPage}
    {before after : List (DataPage × Nat)} {outputs : List (List (Option Int64))} {cause : Leaf.Error}
    (admitted : checkGroup limits leafLimits selection index = .ok checked)
    (split : checked.data.zipIdx 1 = before ++ (page, ordinal) :: after)
    (earlier : before.mapM (fun (item, i) =>
      Fallback.Snappy.decodePage limits.dictionary leafLimits selection.val checked.entries.toArray item i) = .ok outputs)
    (failed : Fallback.Snappy.decodePage limits.dictionary leafLimits selection.val checked.entries.toArray page ordinal =
      .error cause) : readGroup limits leafLimits selection index = .error cause :=
  Fallback.Snappy.readGroupUsing_first_page_error admitted split earlier failed

/-- A failed source group takes precedence over output admission and retains its original index. -/
theorem convert_first_error {limits : Limits} {inputLimits : Events.ToIpc.Limits}
    {outputLimits : Arrow.ObservationLimits} {input : Bytes} {ordinal index : Nat}
    {selection : Selection} {before after : List Nat} {groups : List (Slots selection.val)} {cause : Leaf.Error}
    (opened : openBound inputLimits input ordinal = .ok selection)
    (split : List.range selection.val.snapshot.groupCount = before ++ index :: after)
    (earlier : before.mapM (readGroup limits inputLimits.leaf selection) = .ok groups)
    (failed : readGroup limits inputLimits.leaf selection index = .error cause) :
    convert limits inputLimits outputLimits input ordinal = .error (.source (.groupFailure index cause)) :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.convert_first_error
    opened split earlier failed

end Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required
