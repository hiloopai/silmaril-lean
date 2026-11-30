module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.Defs
import Silmaril.Formats.Parquet.Timestamp.Leaf.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required.Thms
import Silmaril.Formats.Parquet.DictionaryIndex.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Dictionary.Snappy.Thms
import Silmaril.Formats.Parquet.ScalarPage.Thms
import Silmaril.Formats.Parquet.Timestamp.Page.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Dictionary.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Fallback.Snappy.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Fallback.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.ToIpc.Thms

public section

open Silmaril.Numeric.Timestamp (Ticks)

namespace Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required
open Leaf (Bound Slots)
open Leaf.Dictionary (CheckedChunk FramedChunk DataPage)

private theorem bind_ok {α β ε : Type} {input : Except ε α}
    {next : α → Except ε β} {out : β} (h : (input >>= next) = .ok out) :
    ∃ value, input = .ok value ∧ next value = .ok out := by
  cases input with
  | error => contradiction
  | ok value => exact ⟨value, rfl, h⟩

theorem planData_wire {bound : Bound} {frame : Parquet.Page.Frame} {page : DataPage}
    (planned : planData bound frame = .ok page) :
    page.frame = frame ∧
      Timestamp.Page.parameters bound.binding.leaf bound.levels 7 frame.value = .ok page.params ∧
      page.params.schema = ⟨0, 0⟩ ∧ page.params.version = .v1 3 3 ∧
      Leaf.Fallback.admits page.params.encoding = true := by
  obtain ⟨candidate, base, admitted⟩ := bind_ok planned
  obtain ⟨kept, _, _, parameters, tag⟩ := Leaf.Lz4Raw.Dictionary.V1.planData_wire base
  dsimp only at admitted
  split at admitted
  · contradiction
  · rename_i levels
    split at admitted
    · rename_i version
      cases admitted
      exact ⟨kept, parameters, not_ne_iff.mp levels, version, tag⟩
    · contradiction

private theorem frameGroup_original {limits : Limits} {leafLimits : Leaf.Limits}
    {selection : Selection} {index : Nat} {framed : FramedChunk}
    (accepted : frameGroup limits leafLimits selection index = .ok framed) :
    ∃ chunk, Leaf.Internal.selectChunkFor leafLimits selection.val
        (.lz4RawRequiredDictionary selection.property) index = .ok chunk ∧
      Leaf.Dictionary.frameGroupFrom limits.dictionary leafLimits selection.val (.ok chunk) = .ok framed := by
  obtain ⟨chunk, selected, result⟩ := bind_ok accepted
  cases original : Leaf.Dictionary.frameGroupFrom limits.dictionary leafLimits selection.val (.ok chunk) with
  | ok kept => exact ⟨chunk, selected, by simpa [original] using result⟩
  | error cause => cases cause <;> simp [original] at result

theorem checkGroupUsing_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {checked : CheckedChunk}
    {plan : Parquet.Page.Frame → Except Leaf.DictionaryPageError DataPage}
    (keepsFrame : ∀ {frame page}, plan frame = .ok page → page.frame = frame)
    (admits : ∀ {frame page}, plan frame = .ok page → Leaf.Fallback.admits page.params.encoding = true)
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
      Leaf.Lz4Raw.Dictionary.V1.readEntries limits.toLimits leafLimits bound checked.dictionary = .ok checked.entries ∧
      (∀ page ∈ checked.data, plan page.frame = .ok page) ∧
      (Leaf.Fallback.Ordered checked.data ∨ ∀ page ∈ checked.data, page.params.encoding = 8) ∧
      ((checked.data.map (fun page => (indexCharge page).1)).sum ≤ limits.indexBudget.bytes ∧
        (checked.data.map (fun page => (indexCharge page).2)).sum ≤ limits.indexBudget.values) ∧
      (checked.data.map (·.params.numValues)).sum = checked.chunk.group.numRows.toNat := by
  unfold checkGroupUsing at accepted
  obtain ⟨framed, framedOk, accepted⟩ := bind_ok accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  rename_i capped
  obtain ⟨chunk, dictionary, order, entries, plans, valid, rows⟩ :=
    Leaf.Dictionary.checkFramedUsing_wire keepsFrame accepted
  obtain ⟨_, selected, original⟩ := frameGroup_original framedOk
  obtain ⟨same, stored, frames, chain, dictionaryOffset, dataOffset⟩ :=
    Leaf.Dictionary.frameGroupFrom_wire original
  have selected := (Except.ok.inj same) ▸ selected
  obtain ⟨group, column, _, _, count, codec, _, _, _, _⟩ :=
    Leaf.selectChunkFor_sound (policy := .lz4RawRequiredDictionary selection.property) selected
  have frameOrder : checked.frames = framed.frames := by
    simp [CheckedChunk.frames, FramedChunk.frames, dictionary, order]
  have dataHead := congrArg List.head? order
  rw [List.head?_map] at dataHead
  have offset := congrArg (Option.map (fun frame : Parquet.Page.Frame => (frame.header.start : Int))) dataHead
  obtain ⟨⟨⟩, sequence, budgeted⟩ := bind_ok valid
  refine ⟨chunk ▸ group, chunk ▸ column, chunk ▸ ?_, chunk ▸ count, chunk ▸ stored, ?_, ?_, ?_, ?_, ?_,
    entries, plans, Leaf.Lz4Raw.Dictionary.V1.checkSequence_wire sequence (fun page member => by
      exact admits (plans page member)), Leaf.Lz4Raw.Dictionary.V1.checkIndexBudgetWith_sound budgeted, rows⟩
  · simpa [Leaf.Internal.ChunkPolicy.admitsCodec] using codec
  · simpa [frameOrder] using Nat.le_of_not_gt capped
  · simpa [chunk, frameOrder] using frames
  · simpa [chunk, frameOrder] using chain
  · simpa [chunk, dictionary] using dictionaryOffset
  · simpa [Option.map_map, Function.comp_def, FramedChunk.data, ← dataOffset, chunk] using offset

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
  checkGroupUsing_wire (fun read => (planData_wire read).1)
    (fun read => (planData_wire read).2.2.2.2) accepted

private theorem required_body {encoding : Int} {params : ScalarPage.Parameters}
    {limits : ScalarPage.Limits} {source : Bytes} {prepared : ScalarPage.Prepared}
    (schema : params.schema = ⟨0, 0⟩) (version : params.version = .v1 3 3)
    (read : ScalarPage.prepareFor encoding params limits source = .ok prepared) :
    params.sizes.uncompressed ≤ limits.uncompressedBytes ∧
    ScalarPage.ExactPayload params.sizes.compressed params.sizes.uncompressed
      params.codec source.toList prepared.scalars.toList ∧
    prepared.mask = List.replicate params.numValues true := by
  obtain ⟨layout, checked, wire⟩ := ScalarPage.prepareFor_sound read
  have required : layout = .required := by
    unfold ScalarPage.validateFor at checked
    simp [schema, FlatPage.LevelSchema.layout?] at checked
    split_ifs at checked
    cases checked
    rfl
  subst layout
  rw [ScalarPage.PreparedWire, version] at wire
  obtain ⟨_, _, body, sections, expanded, split, mask, scalars⟩ := wire
  change Except.ok ⟨Bytes.empty, Bytes.ofList body⟩ = .ok sections at split
  cases split
  have all := (FlatPage.readMask_ok_iff.mp mask).2.2.2.2
  exact ⟨Leaf.Dictionary.Snappy.expanded_bound checked, by simpa [scalars] using expanded, all⟩

theorem page_wire {limits : Limits} {leafLimits : Leaf.Limits} {bound : Bound}
    {entries : Array Int64} {page : DataPage} {slots : List (Option Int64)}
    (planned : planData bound page.frame = .ok page)
    (decoded : Leaf.Fallback.Snappy.DataWire limits.dictionary leafLimits bound entries page slots) :
    ∃ (status : Parquet.Page.Checksum.Status) (prepared : ScalarPage.Prepared),
      Parquet.Page.Checksum.verify leafLimits.page.compressedBytes bound.snapshot.bytes page.frame = .ok status ∧
      page.params.sizes.uncompressed ≤ leafLimits.page.uncompressedBytes ∧
      ScalarPage.ExactPayload page.frame.value.compressedSize page.frame.value.uncompressedSize 7
        (Leaf.Internal.body bound page.frame).toList prepared.scalars.toList ∧
      slots.map Option.isSome = List.replicate page.params.numValues true ∧
      ((page.params.encoding = 8 ∧ indexCharge page = (prepared.scalars.length, slots.length) ∧
        ∃ indices, DictionaryIndex.readIndices limits.dictionary.indices slots.length prepared.scalars = .ok indices ∧
          indices.map (fun index => entries[index]?) = (slots.filterMap id).map some) ∨
       (page.params.encoding = 0 ∧ Plain.decodeInt64 slots.length prepared.scalars = .ok (slots.filterMap id))) := by
  obtain ⟨_, parameters, schema, version, _⟩ := planData_wire planned
  obtain ⟨_, _, codec, sizes, _⟩ := Timestamp.Page.parameters_sound parameters
  obtain ⟨status, verified, count, references | plain⟩ := decoded
  · obtain ⟨tag, decoded⟩ := references
    obtain ⟨_, prepared, indices, preparedOk, indicesOk, mask, words⟩ :=
      DictionaryIndex.decode_ok_iff.mp decoded
    obtain ⟨bounded, expanded, present⟩ := required_body schema version preparedOk
    have countTrue : prepared.mask.count true = slots.length := by
      simp [present, count]
    have fullSize : prepared.scalars.length = page.params.sizes.uncompressed := by
      simpa using expanded.2.1
    exact ⟨status, prepared, verified, bounded, by simpa [codec, sizes] using expanded,
      mask.trans present, .inl ⟨tag, by simp [indexCharge, tag, fullSize, count], indices, countTrue ▸ indicesOk, words⟩⟩
  · obtain ⟨tag, decoded⟩ := plain
    obtain ⟨prepared, words, preparedOk, readWords, mask, values, _, _⟩ :=
      ScalarPage.decode_sound decoded
    obtain ⟨bounded, expanded, present⟩ := required_body schema version preparedOk
    have countTrue : prepared.mask.count true = slots.length := by
      simp [present, count]
    rw [← values, countTrue] at readWords
    exact ⟨status, prepared, verified, bounded, by simpa [codec, sizes] using expanded,
      mask.trans present, .inr ⟨tag, readWords⟩⟩

private theorem pages_noNull {limits : Limits} {leafLimits : Leaf.Limits} {bound : Bound}
    {entries : Array Int64} {data : List DataPage} {pages : List (List (Option Int64))}
    (masks : ∀ page ∈ data, ∀ {slots},
      Leaf.Fallback.Snappy.DataWire limits.dictionary leafLimits bound entries page slots →
      slots.map Option.isSome = List.replicate page.params.numValues true)
    (decoded : List.Forall₂ (Leaf.Fallback.Snappy.DataWire limits.dictionary leafLimits bound entries) data pages) :
    none ∉ pages.flatten := by
  induction decoded with
  | nil => simp
  | @cons page slots rest pages decoded _ ih =>
    have mask := masks page (by simp) decoded
    have present : none ∉ slots := by
      intro missing
      have absent : false ∈ slots.map Option.isSome := List.mem_map_of_mem missing
      simp [mask] at absent
    simpa [List.mem_append] using
      And.intro present (ih fun item member => masks item (List.mem_cons_of_mem _ member))

theorem readGroupUsing_wire {limits : Limits} {leafLimits : Leaf.Limits} {bound : Bound}
    {admission : Except Leaf.Error CheckedChunk} {slots : Slots bound}
    (tags : ∀ {checked}, admission = .ok checked →
      ∀ page ∈ checked.data, page.params.encoding = 8 ∨ page.params.encoding = 0)
    (rows : ∀ {checked}, admission = .ok checked →
      (checked.data.map (·.params.numValues)).sum = checked.chunk.group.numRows.toNat)
    (masks : ∀ {checked}, admission = .ok checked → ∀ page ∈ checked.data, ∀ {words},
      Leaf.Fallback.Snappy.DataWire limits.dictionary leafLimits bound checked.entries.toArray page words →
      words.map Option.isSome = List.replicate page.params.numValues true)
    (read : Leaf.Fallback.Snappy.readGroupUsing limits.dictionary leafLimits bound admission = .ok slots) :
    ∃ checked pages, admission = .ok checked ∧
      List.Forall₂ (Leaf.Fallback.Snappy.DataWire limits.dictionary leafLimits bound checked.entries.toArray)
        checked.data pages ∧
      slots.map (Option.map Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
      none ∉ slots ∧ slots.length = checked.chunk.group.numRows.toNat := by
  obtain ⟨checked, pages, accepted, data, mapped, count⟩ :=
    Leaf.Fallback.Snappy.readGroupUsing_tags_wire tags read
  refine ⟨checked, pages, accepted, data, ?_, ?_, count.trans (rows accepted)⟩
  · rw [mapped, List.map_map]
    exact List.map_congr_left fun value _ => by cases value <;> rfl
  · rw [mapped]
    intro missing
    obtain ⟨word, member, maps⟩ := List.mem_map.mp missing
    cases word with
    | none => exact pages_noNull (limits := limits) (masks accepted) data member
    | some word => cases maps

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
    simpa [Leaf.Fallback.admits] using (planData_wire (plans accepted page member)).2.2.2.2
  apply readGroupUsing_wire (limits := limits) tags ?_ ?_ read
  · intro checked accepted
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rows⟩ := checkGroup_wire accepted
    exact rows
  · intro checked accepted page member words decoded
    obtain ⟨_, _, _, _, _, mask, _⟩ := page_wire (limits := limits) (plans accepted page member) decoded
    exact mask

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

end Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required
