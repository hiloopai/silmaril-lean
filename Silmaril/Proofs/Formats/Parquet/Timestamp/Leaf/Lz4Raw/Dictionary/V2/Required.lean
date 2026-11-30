module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.Defs
import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.Thms
import Silmaril.Formats.Parquet.DictionaryIndex.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import Silmaril.Formats.Parquet.ScalarPage.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Dictionary.Snappy.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.ToIpc.Thms

public section

open Silmaril.Numeric.Timestamp (Ticks)

namespace Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required
open Leaf (Bound Slots)
open Leaf.Dictionary (CheckedChunk FramedChunk DataPage)

theorem planData_wire {bound : Bound} {frame : Parquet.Page.Frame} {page : DataPage}
    (planned : planData bound frame = .ok page) :
    page.frame = frame ∧ Leaf.Fallback.admits page.params.encoding = true ∧
      Leaf.Lz4Raw.Dictionary.V2.planData bound frame = .ok page ∧
      ∃ header, frame.value.kind = .dataV2 header ∧ page.params.schema = ⟨0, 0⟩ ∧
        page.params.numValues = header.numValues ∧ header.numRows = header.numValues ∧
        header.numNulls = 0 ∧ header.repetitionBytes = 0 ∧ header.definitionBytes = 0 := by
  cases base : Leaf.Lz4Raw.Dictionary.V2.planData bound frame with
  | error cause => simp [planData, base, Bind.bind, Except.bind] at planned
  | ok candidate =>
    obtain ⟨kept, header, kind, allowed, params⟩ := Leaf.Lz4Raw.Dictionary.V2.planData_wire base
    simp only [planData, base, Bind.bind, Except.bind, params] at planned
    split_ifs at planned with schema nulls rows repetitions definitions
    cases planned
    exact ⟨kept, by simpa [params] using allowed, rfl, header, kind,
      by simpa [params] using schema, by simp [params], by simpa using rows,
      by simpa using nulls, by simpa using repetitions, by simpa using definitions⟩

theorem page_wire {limits : Limits} {leafLimits : Leaf.Limits} {bound : Bound}
    {entries : Array Int64} {page : DataPage} {slots : List (Option Int64)}
    (planned : planData bound page.frame = .ok page)
    (decoded : Leaf.Fallback.Snappy.DataWire limits.dictionary leafLimits bound entries page slots) :
    ∃ (header : Parquet.Page.DataV2) (prepared : ScalarPage.Prepared),
      page.frame.value.kind = .dataV2 header ∧
      header.numRows = slots.length ∧ header.numValues = slots.length ∧ header.numNulls = 0 ∧
      header.repetitionBytes = 0 ∧ header.definitionBytes = 0 ∧
      Leaf.Lz4Raw.Dictionary.V2.BodyWire bound page.frame leafLimits.page header .empty
        (Leaf.Internal.body bound page.frame).toList prepared.scalars.toList ∧
      slots.map Option.isSome = List.replicate page.params.numValues true ∧
      ((page.params.encoding = 8 ∧ indexCharge page = (prepared.scalars.length, slots.length) ∧
        ∃ indices, DictionaryIndex.readIndices limits.dictionary.indices slots.length prepared.scalars = .ok indices ∧
          indices.map (fun index => entries[index]?) = (slots.filterMap id).map some) ∨
       (page.params.encoding = 0 ∧ Plain.decodeInt64 slots.length prepared.scalars = .ok (slots.filterMap id))) := by
  obtain ⟨_, _, base, header, kind, schema, values, rows, nulls, repetitions, definitions⟩ := planData_wire planned
  obtain ⟨_, _, _, _, params⟩ := Leaf.Lz4Raw.Dictionary.V2.planData_wire base
  obtain ⟨status, verified, count, branches⟩ := decoded
  have bodyFrom {encoding : Int} {prepared : ScalarPage.Prepared}
      (preparedOk : ScalarPage.prepareFor encoding page.params leafLimits.page
        (Leaf.Internal.body bound page.frame) = .ok prepared) :
      Leaf.Lz4Raw.Dictionary.V2.BodyWire bound page.frame leafLimits.page header .empty
        (Leaf.Internal.body bound page.frame).toList prepared.scalars.toList ∧
      prepared.mask = List.replicate page.params.numValues true := by
    obtain ⟨layout, checked, wire⟩ := ScalarPage.prepareFor_sound preparedOk
    have required : layout = .required := by
      unfold ScalarPage.validateFor at checked
      simp [schema, FlatPage.LevelSchema.layout?] at checked
      split_ifs at checked
      cases checked
      rfl
    subst layout
    obtain ⟨found, levels, stored, foundKind, _, body, mask, _, _⟩ :=
      Leaf.Lz4Raw.Dictionary.V2.body_wire base verified (Leaf.Dictionary.Snappy.expanded_bound checked) wire
    rw [kind] at foundKind
    cases foundKind
    have ⟨empty, all⟩ := (FlatPage.readMask_ok_iff.mp mask).2.2.2
    subst levels
    have whole : (Leaf.Internal.body bound page.frame).toList = stored := by simpa using body.split
    exact ⟨whole.symm ▸ body, values ▸ all⟩
  rcases branches with references | plain
  · obtain ⟨tag, read⟩ := references
    obtain ⟨_, prepared, indices, preparedOk, indicesOk, mask, words⟩ := DictionaryIndex.decode_ok_iff.mp read
    obtain ⟨body, present⟩ := bodyFrom preparedOk
    have countTrue : prepared.mask.count true = slots.length := by simp [present, count]
    have fullSize : prepared.scalars.length = page.params.sizes.uncompressed := by
      rw [params]
      simpa [definitions] using body.suffix.2.1
    refine ⟨header, prepared, kind, rows.trans (values.symm.trans count.symm), values.symm.trans count.symm,
      nulls, repetitions, definitions, body, mask.trans present, .inl ⟨tag, ?_, indices, countTrue ▸ indicesOk, words⟩⟩
    simp [Leaf.Lz4Raw.Dictionary.V1.Required.indexCharge, tag, fullSize, count]
  · obtain ⟨tag, read⟩ := plain
    obtain ⟨prepared, words, preparedOk, readWords, mask, valuesRead, _, _⟩ := ScalarPage.decode_sound read
    obtain ⟨body, present⟩ := bodyFrom preparedOk
    have countTrue : prepared.mask.count true = slots.length := by simp [present, count]
    rw [← valuesRead, countTrue] at readWords
    exact ⟨header, prepared, kind, rows.trans (values.symm.trans count.symm), values.symm.trans count.symm,
      nulls, repetitions, definitions, body, mask.trans present, .inr ⟨tag, readWords⟩⟩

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
      (Leaf.Fallback.Ordered checked.data ∨ ∀ page ∈ checked.data, page.params.encoding = 8) ∧
      ((checked.data.map (fun page => (indexCharge page).1)).sum ≤ limits.indexBudget.bytes ∧
        (checked.data.map (fun page => (indexCharge page).2)).sum ≤ limits.indexBudget.values) ∧
      (checked.data.map (·.params.numValues)).sum = checked.chunk.group.numRows.toNat :=
  Leaf.Lz4Raw.Dictionary.V1.Required.checkGroupUsing_wire
    (fun read => (planData_wire read).1) (fun read => (planData_wire read).2.1) accepted

theorem readGroup_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection} {index : Nat}
    {slots : Slots selection.val} (read : readGroup limits leafLimits selection index = .ok slots) :
    ∃ checked pages, checkGroup limits leafLimits selection index = .ok checked ∧
      List.Forall₂ (Leaf.Fallback.Snappy.DataWire limits.dictionary leafLimits selection.val checked.entries.toArray)
        checked.data pages ∧
      slots.map (Option.map Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
      none ∉ slots ∧ slots.length = checked.chunk.group.numRows.toNat := by
  have plans {checked} (accepted : checkGroup limits leafLimits selection index = .ok checked) :
      ∀ page ∈ checked.data, planData selection.val page.frame = .ok page := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, planned, _, _, _⟩ := checkGroup_wire accepted
    exact planned
  have tags {checked} (accepted : checkGroup limits leafLimits selection index = .ok checked) :
      ∀ page ∈ checked.data, page.params.encoding = 8 ∨ page.params.encoding = 0 := by
    intro page member
    simpa [Leaf.Fallback.admits] using (planData_wire (plans accepted page member)).2.1
  apply Leaf.Lz4Raw.Dictionary.V1.Required.readGroupUsing_wire (limits := limits) tags ?_ ?_ read
  · intro checked accepted
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rows⟩ := checkGroup_wire accepted
    exact rows
  · intro checked accepted page member words decoded
    obtain ⟨_, _, _, _, _, _, _, _, _, mask, _⟩ := page_wire (limits := limits) (plans accepted page member) decoded
    exact mask

theorem readGroup_first_header_error {limits : Limits} {leafLimits : Leaf.Limits}
    {selection : Selection} {index ordinal : Nat} {framed : FramedChunk} {frame : Parquet.Page.Frame}
    {before after : List (Parquet.Page.Frame × Nat)} {pages : List DataPage} {cause : Leaf.DictionaryPageError}
    (framedOk : frameGroup limits leafLimits selection index = .ok framed)
    (expandedFits : (framed.frames.map (·.value.uncompressedSize)).sum ≤ limits.maxExpandedChunkBytes)
    (split : framed.data.zipIdx 1 = before ++ (frame, ordinal) :: after)
    (earlier : before.mapM (fun (item, i) =>
      (planData selection.val item).mapError (Leaf.Dictionary.atFrame i item)) = .ok pages)
    (failed : planData selection.val frame = .error cause) :
    readGroup limits leafLimits selection index = .error (.dictionaryPage ordinal frame.header.start cause) := by
  have rejected : (framed.data.zipIdx 1).mapM (fun (item, i) =>
      (planData selection.val item).mapError (Leaf.Dictionary.atFrame i item)) =
      .error (.dictionaryPage ordinal frame.header.start cause) := by
    rw [split, List.mapM_append, earlier]
    simp [failed, Leaf.Dictionary.atFrame, Except.mapError, Bind.bind, Except.bind]
  simp [readGroup, checkGroup, Leaf.Fallback.Snappy.readGroupUsing,
    Leaf.Lz4Raw.Dictionary.V1.Required.checkGroupUsing, Leaf.Dictionary.checkFramedUsing,
    framedOk, not_lt_of_ge expandedFits, rejected, Bind.bind, Except.bind]

theorem convert_readback {limits : Limits} {inputLimits : Leaf.Events.ToIpc.Limits}
    {outputLimits : Arrow.ObservationLimits} {input : Bytes} {ordinal : Nat} {wire : KBytes}
    (written : convert limits inputLimits outputLimits input ordinal = .ok wire) :
    ∃ selection, openLeaf inputLimits.snapshot input ordinal = .ok selection ∧
      let bound := selection.val
      let reference := Leaf.Events.referenceGroupsWith (readGroup limits inputLimits.leaf selection)
        (List.range bound.snapshot.groupCount)
      reference.2 = .eos ∧ ∃ result, Arrow.TimestampStream.read outputLimits.ipc wire = .ok result ∧
        result.binding = Leaf.Events.ToIpc.selectedBinding bound ∧
        result.binding.nullable = false ∧
        result.binding.metadata.unit = bound.binding.descriptor.unit.tickUnit ∧
        result.binding.metadata.timezone =
          (if bound.binding.descriptor.isAdjustedToUTC then some "UTC" else none) ∧
        result.batches.map Arrow.TimestampBatch.Writer.tickCounts =
          reference.1.map (List.map (Option.map Ticks.ticks)) := by
  cases opened : openBound inputLimits input ordinal with
  | error cause => simp [convert, opened, Bind.bind, Except.bind] at written
  | ok selection =>
    have bound := (Leaf.Events.ToIpc.openSelectionUsing_sound opened).1
    have emitted : Leaf.Events.ToIpc.emit outputLimits (readBound limits inputLimits.leaf selection) = .ok wire := by
      simpa [convert, opened, Bind.bind, Except.bind] using written
    obtain ⟨ended, result, read, binding, ticks⟩ := Leaf.Events.ToIpc.readBoundWith_readback emitted
    obtain ⟨_, nullable, unit, timezone, _⟩ := Leaf.Events.ToIpc.selectedBinding_exact selection.val
    have required := selection.property.1
    exact ⟨selection, bound, ended, result, read, binding, by simp [binding, nullable, required],
      binding ▸ unit, binding ▸ timezone, ticks⟩

theorem convert_first_error {limits : Limits} {inputLimits : Leaf.Events.ToIpc.Limits}
    {outputLimits : Arrow.ObservationLimits} {input : Bytes} {ordinal index : Nat}
    {selection : Selection} {before after : List Nat} {groups : List (Slots selection.val)} {cause : Leaf.Error}
    (opened : openBound inputLimits input ordinal = .ok selection)
    (split : List.range selection.val.snapshot.groupCount = before ++ index :: after)
    (earlier : before.mapM (readGroup limits inputLimits.leaf selection) = .ok groups)
    (failed : readGroup limits inputLimits.leaf selection index = .error cause) :
    convert limits inputLimits outputLimits input ordinal = .error (.source (.groupFailure index cause)) := by
  have source := Leaf.Events.readBoundWith_first_error split earlier failed
  unfold convert
  rw [opened]
  change Leaf.Events.ToIpc.emit outputLimits (readBound limits inputLimits.leaf selection) = _
  rw [readBound, source]
  exact Leaf.Events.ToIpc.emit_trace_error outputLimits rfl

end Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required
