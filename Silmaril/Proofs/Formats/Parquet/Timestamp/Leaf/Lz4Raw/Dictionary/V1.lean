module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Defs
import Silmaril.Formats.Parquet.Timestamp.Leaf.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Thms
import Silmaril.Formats.Parquet.Timestamp.Page.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Dictionary.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Fallback.Snappy.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Fallback.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.ToIpc.Thms

public section

open Silmaril.Numeric.Timestamp (Ticks)

namespace Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1
open Leaf (Bound Slots)
open Leaf.Dictionary (CheckedChunk FramedChunk DataPage)

theorem openLeaf_wire {limits : Snapshot.Limits} {input : Bytes} {ordinal : Nat}
    {selection : Selection} (opened : openLeaf limits input ordinal = .ok selection) :
    let bound := selection.val
    Snapshot.check (Failure := Unit) limits input = .ok bound.snapshot ∧
      bound.ordinal = ordinal ∧ bound.snapshot.metadata.schema[ordinal]? = some bound.binding.leaf ∧
      Timestamp.readMetadata limits.footer ordinal (Leaf.Internal.metadataBytes bound.snapshot) =
        .ok bound.binding ∧ bound.binding.leaf.repetition = some .optional := by
  obtain ⟨snapshot, binding⟩ := Leaf.openLeaf_sound (Leaf.Lz4Raw.openLeaf_sound opened)
  obtain ⟨_, ordinal, _, _, schema, modern, _⟩ := Leaf.bind_sound binding
  exact ⟨snapshot, ordinal, schema, modern, selection.property.1⟩

theorem planData_wire {bound : Bound} {frame : Parquet.Page.Frame} {page : DataPage}
    (planned : planData bound frame = .ok page) :
    page.frame = frame ∧ ∃ header, frame.value.kind = .dataV1 header ∧
      Timestamp.Page.parameters bound.binding.leaf bound.levels 7 frame.value = .ok page.params ∧
      Leaf.Fallback.admits page.params.encoding = true := by
  cases kind : frame.value.kind with
  | dictionary _ | skipped _ | dataV2 _ =>
    simp [planData, kind] at planned
  | dataV1 header =>
    by_cases admitted : Leaf.Fallback.admits header.encoding = true
    · cases parameters : Timestamp.Page.parameters bound.binding.leaf bound.levels 7 frame.value with
      | error cause => simp [planData, kind, admitted, parameters, Except.map, Except.mapError] at planned
      | ok params =>
        simp [planData, kind, admitted, parameters, Except.map, Except.mapError] at planned
        cases planned
        have observed := (Timestamp.Page.parameters_sound parameters).2.2.2.2
        rw [kind] at observed
        exact ⟨rfl, header, rfl, rfl, by simpa [observed.2.1] using admitted⟩
    · simp [planData, kind, admitted] at planned

private theorem bind_ok {α β ε : Type} {input : Except ε α}
    {next : α → Except ε β} {out : β} (h : (input >>= next) = .ok out) :
    ∃ value, input = .ok value ∧ next value = .ok out := by
  cases input with
  | error => contradiction
  | ok value => exact ⟨value, rfl, h⟩

theorem checkSequence_wire {data : List DataPage} (checked : checkSequence data = .ok ())
    (tags : ∀ page ∈ data, Leaf.Fallback.admits page.params.encoding = true) :
    Leaf.Fallback.Ordered data ∨ ∀ page ∈ data, page.params.encoding = 8 := by
  by_cases fallback : data.any (fun page => page.params.encoding == 0) = true
  · exact .inl (Leaf.Fallback.checkSequence_wire (by simpa [checkSequence, fallback] using checked))
  · refine .inr fun page member => ?_
    have tag : page.params.encoding = 8 ∨ page.params.encoding = 0 := by
      simpa [Leaf.Fallback.admits] using tags page member
    refine tag.resolve_right fun plain => fallback ?_
    exact List.any_eq_true.mpr ⟨page, member, by simp [plain]⟩

theorem checkIndexBudgetWith_sound {charge : DataPage → Nat × Nat} {budget : Hybrid.Limits} {data : List DataPage}
    (checked : checkIndexBudgetWith charge budget data = .ok ()) :
    (data.map (fun page => (charge page).1)).sum ≤ budget.bytes ∧
      (data.map (fun page => (charge page).2)).sum ≤ budget.values := by
  have go (pages : List (DataPage × Nat)) (bytes values : Nat)
      (success : checkIndexBudgetWith.go charge bytes values pages = .ok ()) :
      (pages.map (fun item => (charge item.1).1)).sum ≤ bytes ∧
        (pages.map (fun item => (charge item.1).2)).sum ≤ values := by
    induction pages generalizing bytes values with
    | nil => simp
    | cons head rest ih =>
      rcases head with ⟨page, index⟩
      cases charged : charge page with
      | mk usedBytes usedValues =>
        simp only [checkIndexBudgetWith.go, charged] at success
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
      readEntries limits leafLimits bound checked.dictionary = .ok checked.entries ∧
      (∀ page ∈ checked.data, planData bound page.frame = .ok page) ∧
      (Leaf.Fallback.Ordered checked.data ∨ ∀ page ∈ checked.data, page.params.encoding = 8) ∧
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
    Leaf.Dictionary.frameGroupFrom_wire framedOk
  obtain ⟨group, column, _, _, _, codec, _, _, _, _⟩ := Leaf.selectChunkFor_sound selected
  have frameOrder : checked.frames = framed.frames := by
    simp [CheckedChunk.frames, FramedChunk.frames, dictionary, order]
  have dataHead := congrArg List.head? order
  rw [List.head?_map] at dataHead
  have offset := congrArg (Option.map (fun frame : Parquet.Page.Frame => (frame.header.start : Int))) dataHead
  refine ⟨chunk ▸ group, chunk ▸ column, chunk ▸ ?_, chunk ▸ stored, ?_, ?_, ?_, ?_, ?_,
    entries, plans, checkSequence_wire valid (fun page member => by
      obtain ⟨_, _, _, _, tags⟩ := planData_wire (plans page member)
      exact tags), rows⟩
  · simpa [Leaf.Internal.ChunkPolicy.admitsCodec] using codec
  · simpa [frameOrder] using Nat.le_of_not_gt capped
  · simpa [chunk, frameOrder] using frames
  · simpa [chunk, frameOrder] using chain
  · simpa [chunk, dictionary] using dictionaryOffset
  · simpa [Option.map_map, Function.comp_def, FramedChunk.data, ← dataOffset, chunk] using offset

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
    obtain ⟨_, _, _, _, _, _, _, _, _, _, plans, _, _⟩ := checkGroup_wire accepted
    intro page member
    obtain ⟨_, _, _, _, tag⟩ := planData_wire (plans page member)
    simpa [Leaf.Fallback.admits] using tag
  obtain ⟨checked, pages, accepted, data, mapped, count⟩ :=
    Leaf.Fallback.Snappy.readGroupUsing_tags_wire tags read
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rows⟩ := checkGroup_wire accepted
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

end Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1
