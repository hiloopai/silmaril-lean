module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Defs
import Silmaril.Formats.Parquet.Timestamp.Leaf.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Dictionary.Snappy.Thms
import Silmaril.Formats.Parquet.ScalarPage.Thms
import Silmaril.Formats.Parquet.Timestamp.Page.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Dictionary.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Fallback.Snappy.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Fallback.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.ToIpc.Thms

public section

open Silmaril.Numeric.Timestamp (Ticks)

namespace Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2
open Leaf (Bound Slots)
open Leaf.Dictionary (CheckedChunk FramedChunk DataPage)

theorem planData_wire {bound : Bound} {frame : Parquet.Page.Frame} {page : DataPage}
    (planned : planData bound frame = .ok page) :
    page.frame = frame ∧ ∃ header, frame.value.kind = .dataV2 header ∧
      Leaf.Fallback.admits header.encoding = true ∧
      page.params = ⟨⟨frame.value.compressedSize, frame.value.uncompressedSize⟩, bound.levels,
        header.numValues, 7, header.encoding, .v2 header.numNulls header.numRows
          header.repetitionBytes header.definitionBytes (some header.isCompressed)⟩ := by
  cases kind : frame.value.kind with
  | dictionary _ | skipped _ | dataV1 _ =>
    simp [planData, kind] at planned
  | dataV2 header =>
    by_cases admitted : Leaf.Fallback.admits header.encoding = true
    · cases parameters : Timestamp.Page.parameters bound.binding.leaf bound.levels 7 frame.value with
      | error cause => simp [planData, kind, admitted, parameters, Except.map, Except.mapError] at planned
      | ok params =>
        simp [planData, kind, admitted, parameters, Except.map, Except.mapError] at planned
        cases planned
        have observed := (Timestamp.Page.parameters_sound parameters).2.2.2.2
        rw [kind] at observed
        refine ⟨rfl, header, rfl, admitted, ?_⟩
        have fields := Timestamp.Page.parameters_sound parameters
        rcases params with ⟨sizes, schema, count, codec, encoding, version⟩
        obtain ⟨_, schemaExact, codecExact, sizesExact, _⟩ := fields
        obtain ⟨countExact, tagExact, versionExact⟩ := observed
        change schema = bound.levels at schemaExact
        change codec = 7 at codecExact
        change sizes = ⟨frame.value.compressedSize, frame.value.uncompressedSize⟩ at sizesExact
        dsimp only at countExact tagExact versionExact
        simp [schemaExact, codecExact, sizesExact, countExact, tagExact, versionExact]
    · simp [planData, kind, admitted] at planned

private theorem bind_ok {α β ε : Type} {input : Except ε α}
    {next : α → Except ε β} {out : β} (h : (input >>= next) = .ok out) :
    ∃ value, input = .ok value ∧ next value = .ok out := by
  cases input with
  | error => contradiction
  | ok value => exact ⟨value, rfl, h⟩

private theorem checkSequence_wire {data : List DataPage} (checked : Leaf.Lz4Raw.Dictionary.V1.checkSequence data = .ok ())
    (tags : ∀ page ∈ data, Leaf.Fallback.admits page.params.encoding = true) :
    Leaf.Fallback.Ordered data ∨ ∀ page ∈ data, page.params.encoding = 8 := by
  by_cases fallback : data.any (fun page => page.params.encoding == 0) = true
  · exact .inl (Leaf.Fallback.checkSequence_wire (by simpa [Leaf.Lz4Raw.Dictionary.V1.checkSequence, fallback] using checked))
  · refine .inr fun page member => ?_
    have tag : page.params.encoding = 8 ∨ page.params.encoding = 0 := by
      simpa [Leaf.Fallback.admits] using tags page member
    refine tag.resolve_right fun plain => fallback ?_
    exact List.any_eq_true.mpr ⟨page, member, by simp [plain]⟩

private theorem frameGroup_original {limits : Limits} {leafLimits : Leaf.Limits}
    {selection : Selection} {index : Nat} {framed : FramedChunk}
    (accepted : frameGroup limits leafLimits selection index = .ok framed) :
    Leaf.Lz4Raw.Dictionary.V1.frameGroup limits.toLimits leafLimits selection index = .ok framed := by
  cases original : Leaf.Lz4Raw.Dictionary.V1.frameGroup limits.toLimits leafLimits selection index with
  | ok value => simpa [frameGroup, original] using accepted
  | error cause =>
    cases cause <;> simp [frameGroup, original] at accepted
    case framing cause =>
      cases selected : Leaf.Internal.selectChunkFor leafLimits selection.val
          (.lz4RawDictionary selection.property) index <;>
        simp [selected, Bind.bind, Except.bind] at accepted

theorem checkIndexBudget_sound {budget : Hybrid.Limits} {data : List DataPage}
    (checked : checkIndexBudget budget data = .ok ()) :
    (data.map (fun page => (indexCharge page).1)).sum ≤ budget.bytes ∧
      (data.map (fun page => (indexCharge page).2)).sum ≤ budget.values := by
  have go (pages : List (DataPage × Nat)) (bytes values : Nat)
      (success : checkIndexBudget.go bytes values pages = .ok ()) :
      (pages.map (fun item => (indexCharge item.1).1)).sum ≤ bytes ∧
        (pages.map (fun item => (indexCharge item.1).2)).sum ≤ values := by
    induction pages generalizing bytes values with
    | nil => simp
    | cons head rest ih =>
      rcases head with ⟨page, index⟩
      cases charged : indexCharge page with
      | mk usedBytes usedValues =>
        simp only [checkIndexBudget.go, charged] at success
        split_ifs at success with bytesFit valuesFit
        obtain ⟨remainingBytes, remainingValues⟩ := ih _ _ success
        simp only [List.map_cons, List.sum_cons, charged]
        omega
  have budgeted := go (data.zipIdx 1) budget.bytes budget.values checked
  rw [← List.zipIdx_map_fst 1 data, List.map_map, List.map_map]
  exact budgeted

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
      Leaf.Lz4Raw.Dictionary.V1.readEntries limits.toLimits leafLimits bound checked.dictionary = .ok checked.entries ∧
      (∀ page ∈ checked.data, planData bound page.frame = .ok page) ∧
      (Leaf.Fallback.Ordered checked.data ∨ ∀ page ∈ checked.data, page.params.encoding = 8) ∧
      ((checked.data.map (fun page => (indexCharge page).1)).sum ≤ limits.indexBudget.bytes ∧
        (checked.data.map (fun page => (indexCharge page).2)).sum ≤ limits.indexBudget.values) ∧
      (checked.data.map (·.params.numValues)).sum = checked.chunk.group.numRows.toNat := by
  unfold checkGroup at accepted
  obtain ⟨framed, framedOk, accepted⟩ := bind_ok accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  rename_i capped
  obtain ⟨chunk, dictionary, order, entries, plans, valid, rows⟩ :=
    Leaf.Dictionary.checkFramedUsing_wire (fun read => (planData_wire read).1) accepted
  obtain ⟨selected, stored, frames, chain, dictionaryOffset, dataOffset⟩ :=
    Leaf.Dictionary.frameGroupFrom_wire (frameGroup_original framedOk)
  obtain ⟨group, column, _, _, _, codec, _, _, _, _⟩ := Leaf.selectChunkFor_sound (policy := .lz4RawDictionary selection.property) selected
  have frameOrder : checked.frames = framed.frames := by
    simp [CheckedChunk.frames, FramedChunk.frames, dictionary, order]
  have dataHead := congrArg List.head? order
  rw [List.head?_map] at dataHead
  have offset := congrArg (Option.map (fun frame : Parquet.Page.Frame => (frame.header.start : Int))) dataHead
  obtain ⟨⟨⟩, sequence, budgeted⟩ := bind_ok valid
  refine ⟨chunk ▸ group, chunk ▸ column, chunk ▸ ?_, chunk ▸ stored, ?_, ?_, ?_, ?_, ?_,
    entries, plans, checkSequence_wire sequence (fun page member => by
      obtain ⟨_, _, _, tags, params⟩ := planData_wire (plans page member)
      simpa [params] using tags), checkIndexBudget_sound budgeted, rows⟩
  · simpa [Leaf.Internal.ChunkPolicy.admitsCodec] using codec
  · simpa [frameOrder] using Nat.le_of_not_gt capped
  · simpa [chunk, frameOrder] using frames
  · simpa [chunk, frameOrder] using chain
  · simpa [chunk, dictionary] using dictionaryOffset
  · simpa [Option.map_map, Function.comp_def, FramedChunk.data, ← dataOffset, chunk] using offset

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
      (page.params.encoding = 8 → indexCharge page = (prepared.scalars.length, prepared.mask.count true)) := by
  obtain ⟨_, header, kind, _, params⟩ := planData_wire planned
  rw [params] at wire expandedBound
  obtain ⟨_, rows, noRep, storedFits, expandedFits, definitionBound, definitions, encoded,
    definitionSize, split, readMask, present, payload⟩ := wire
  obtain ⟨slice, storedSize, storedBound, checksum⟩ := Leaf.Dictionary.Snappy.stored_verified verified
  have crc : page.frame.value.crc = none ∨ ∃ crc, page.frame.value.crc = some crc ∧
      Compression.crc32Spec (Leaf.Internal.body bound page.frame).toList = crc := by
    cases status with
    | absent => exact .inl checksum
    | valid value => exact .inr ⟨value, checksum⟩
  have body : BodyWire bound page.frame leafLimits.page header definitions encoded prepared.scalars.toList :=
    ⟨slice, storedSize, storedSize ▸ storedBound, crc, expandedBound, noRep, definitionSize,
      definitionBound, ⟨storedFits, expandedFits⟩, split, payload⟩
  refine ⟨header, definitions, encoded, kind, rows, body, readMask, present, ?_⟩
  intro references
  have tag : header.encoding = 8 := by simpa [params] using references
  have size : prepared.scalars.length = page.frame.value.uncompressedSize - header.definitionBytes := by
    simpa using payload.2.1
  simp [indexCharge, params, tag, noRep, size, present]

theorem data_wire {limits : Limits} {leafLimits : Leaf.Limits} {bound : Bound}
    {entries : List Int64} {page : DataPage} {slots : List (Option Int64)}
    (planned : planData bound page.frame = .ok page)
    (decoded : Leaf.Fallback.Snappy.DataWire limits.dictionary leafLimits bound entries.toArray page slots) :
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
        Plain.decodeInt64 (prepared.mask.count true) prepared.scalars = .ok (slots.filterMap id))) := by
  obtain ⟨_, _, _, allowed, params⟩ := planData_wire planned
  have tag : page.params.encoding = 8 ∨ page.params.encoding = 0 := by
    simpa [params, Leaf.Fallback.admits] using allowed
  rcases tag with references | plain
  · obtain ⟨status, layout, prepared, width, runs, indices, checked, boundSize, wire, suffix, hybrid, mask, values⟩ :=
      Leaf.Dictionary.Snappy.data_decodes (Leaf.Fallback.Snappy.dictionary_decodes references decoded)
    obtain ⟨header, definitions, stored, kind, rows, body, levels, present, charged⟩ :=
      body_wire planned checked boundSize wire
    exact ⟨header, layout, definitions, stored, prepared, kind, rows, body, levels, present, mask,
      .inl ⟨references, charged references, width, runs, indices, suffix, hybrid, values⟩⟩
  · obtain ⟨status, layout, prepared, words, checked, boundSize, wire, decoded, mask, values⟩ :=
      Leaf.Fallback.Snappy.plain_decodes plain decoded
    obtain ⟨header, definitions, stored, kind, rows, body, levels, present, _⟩ :=
      body_wire planned checked boundSize wire
    exact ⟨header, layout, definitions, stored, prepared, kind, rows, body, levels, present, mask,
      .inr ⟨plain, values ▸ decoded⟩⟩

theorem readGroup_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection} {index : Nat}
    {slots : Slots selection.val} (read : readGroup limits leafLimits selection index = .ok slots) :
    ∃ checked pages, checkGroup limits leafLimits selection index = .ok checked ∧
      List.Forall₂ (Leaf.Fallback.Snappy.DataWire limits.dictionary leafLimits selection.val checked.entries.toArray)
        checked.data pages ∧
      slots.map Option.isSome = pages.flatten.map Option.isSome ∧
      slots.map (Option.map Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
      slots.length = checked.chunk.group.numRows.toNat := by
  have tags {checked} (accepted : checkGroup limits leafLimits selection index = .ok checked) :
      ∀ page ∈ checked.data, page.params.encoding = 8 ∨ page.params.encoding = 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, plans, _, _, _⟩ := checkGroup_wire accepted
    intro page member
    obtain ⟨_, _, _, tag, params⟩ := planData_wire (plans page member)
    simpa [params, Leaf.Fallback.admits] using tag
  obtain ⟨checked, pages, accepted, data, mapped, count⟩ :=
    Leaf.Fallback.Snappy.readGroupUsing_tags_wire tags read
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rows⟩ := checkGroup_wire accepted
  refine ⟨checked, pages, accepted, data, ?_, ?_, count.trans rows⟩
  · rw [mapped, List.map_map]
    exact List.map_congr_left fun value _ => by cases value <;> rfl
  · rw [mapped, List.map_map]
    exact List.map_congr_left fun value _ => by cases value <;> rfl

theorem convert_readback {limits : Limits} {inputLimits : Leaf.Events.ToIpc.Limits}
    {outputLimits : Arrow.ObservationLimits} {input : Bytes} {ordinal : Nat} {wire : KBytes}
    (written : convert limits inputLimits outputLimits input ordinal = .ok wire) :
    ∃ selection, openLeaf inputLimits.snapshot input ordinal = .ok selection ∧
      let bound := selection.val
      let reference := Leaf.Events.referenceGroupsWith (readGroup limits inputLimits.leaf selection)
        (List.range bound.snapshot.groupCount)
      reference.2 = .eos ∧ ∃ result, Arrow.TimestampStream.read outputLimits.ipc wire = .ok result ∧
        result.binding = Leaf.Events.ToIpc.selectedBinding bound ∧
        result.binding.nullable = true ∧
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
    have optional := selection.property.1
    exact ⟨selection, bound, ended, result, read, binding, by simp [binding, nullable, optional],
      binding ▸ unit, binding ▸ timezone, ticks⟩

end Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2
