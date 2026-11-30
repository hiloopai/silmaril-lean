module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.Defs
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required.Thms
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.Thms
import Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required

public section

open Silmaril.Numeric.Timestamp (Ticks)

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required

open Silmaril.Relational
open Leaf.Dictionary (CheckedChunk DataPage FramedChunk)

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

/-- Admission checks the original required V2 header without rewriting its fields. -/
theorem planData_wire {bound : Bound} {frame : Parquet.Page.Frame} {page : DataPage}
    (planned : planData bound frame = .ok page) :
    page.frame = frame ∧ Fallback.admits page.params.encoding = true ∧
      V2.planData bound frame = .ok page ∧
      ∃ header, frame.value.kind = .dataV2 header ∧ page.params.schema = ⟨0, 0⟩ ∧
        page.params.numValues = header.numValues ∧ header.numRows = header.numValues ∧
        header.numNulls = 0 ∧ header.repetitionBytes = 0 ∧ header.definitionBytes = 0 :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.planData_wire planned

/-- With both level spans empty, the entire original stored body supplies the flag-selected value section. -/
theorem page_wire {limits : Limits} {leafLimits : Leaf.Limits} {bound : Bound}
    {entries : Array Int64} {page : DataPage} {slots : List (Option Int64)}
    (planned : planData bound page.frame = .ok page)
    (decoded : Fallback.Snappy.DataWire limits.dictionary leafLimits bound entries page slots) :
    ∃ (header : Parquet.Page.DataV2) (prepared : ScalarPage.Prepared),
      page.frame.value.kind = .dataV2 header ∧
      header.numRows = slots.length ∧ header.numValues = slots.length ∧ header.numNulls = 0 ∧
      header.repetitionBytes = 0 ∧ header.definitionBytes = 0 ∧
      V2.BodyWire bound page.frame leafLimits.page header .empty
        (Leaf.Internal.body bound page.frame).toList prepared.scalars.toList ∧
      slots.map Option.isSome = List.replicate page.params.numValues true ∧
      ((page.params.encoding = 8 ∧ indexCharge page = (prepared.scalars.length, slots.length) ∧
        ∃ indices, DictionaryIndex.readIndices limits.dictionary.indices slots.length prepared.scalars = .ok indices ∧
          indices.map (fun index => entries[index]?) = (slots.filterMap id).map some) ∨
       (page.params.encoding = 0 ∧ Plain.decodeInt64 slots.length prepared.scalars = .ok (slots.filterMap id))) :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.page_wire planned decoded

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
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.checkGroup_wire accepted

/-- Group output preserves all signed ticks in original page order with no missing slots. -/
theorem readGroup_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection} {index : Nat}
    {slots : Slots selection.val} (read : readGroup limits leafLimits selection index = .ok slots) :
    ∃ checked pages, checkGroup limits leafLimits selection index = .ok checked ∧
      List.Forall₂ (Fallback.Snappy.DataWire limits.dictionary leafLimits selection.val checked.entries.toArray)
        checked.data pages ∧
      slots.map (Option.map Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
      none ∉ slots ∧ slots.length = checked.chunk.group.numRows.toNat :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.readGroup_wire read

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
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.convert_readback written

/-- Events retain one batch per complete original group and the first indexed group error. -/
theorem readBound_reference (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) :
    let reference := Events.referenceGroupsWith (readGroup limits leafLimits selection)
      (List.range selection.val.snapshot.groupCount)
    readBound limits leafLimits selection = .ok ⟨Events.schema selection.val,
      ⟨reference.1.map (AlignedColumns.ofRows ∘ Events.rows selection.val), reference.2⟩⟩ :=
  Events.readBoundWith_reference selection.val (readGroup limits leafLimits selection)

/-- The original group ordinal and all preceding complete batches survive a late read failure. -/
theorem readAll_first_error {snapshot : Snapshot.Limits} {limits : Limits} {leafLimits : Leaf.Limits}
    {input : Bytes} {ordinal index : Nat} {selection : Selection} {before after : List Nat}
    {groups : List (Slots selection.val)} {cause : Leaf.Error}
    (opened : openLeaf snapshot input ordinal = .ok selection)
    (split : List.range selection.val.snapshot.groupCount = before ++ index :: after)
    (earlier : before.mapM (readGroup limits leafLimits selection) = .ok groups)
    (failed : readGroup limits leafLimits selection index = .error cause) :
    readAll snapshot limits leafLimits input ordinal = .ok ⟨Events.schema selection.val,
      ⟨groups.map (AlignedColumns.ofRows ∘ Events.rows selection.val), .readError (.groupFailure index cause)⟩⟩ := by
  simpa [readAll, opened, readBound] using (Events.readBoundWith_first_error split earlier failed)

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
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.convert_first_error
    opened split earlier failed

/-- The first rejected admitted frame header retains its wire ordinal and absolute offset. -/
theorem readGroup_first_header_error {limits : Limits} {leafLimits : Leaf.Limits}
    {selection : Selection} {index ordinal : Nat} {framed : FramedChunk} {frame : Parquet.Page.Frame}
    {before after : List (Parquet.Page.Frame × Nat)} {pages : List DataPage} {cause : Leaf.DictionaryPageError}
    (framedOk : frameGroup limits leafLimits selection index = .ok framed)
    (expandedFits : (framed.frames.map (·.value.uncompressedSize)).sum ≤ limits.maxExpandedChunkBytes)
    (split : framed.data.zipIdx 1 = before ++ (frame, ordinal) :: after)
    (earlier : before.mapM (fun (item, i) =>
      (planData selection.val item).mapError (Leaf.Dictionary.atFrame i item)) = .ok pages)
    (failed : planData selection.val frame = .error cause) :
    readGroup limits leafLimits selection index = .error (.dictionaryPage ordinal frame.header.start cause) :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.readGroup_first_header_error
    framedOk expandedFits split earlier failed

end Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required
