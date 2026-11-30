module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required.Defs
import Silmaril.Formats.Parquet.FlatPage.Thms
import Silmaril.Formats.Parquet.Timestamp.Thms
import Silmaril.Formats.Parquet.Timestamp.Page.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.ToIpc.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required
open Silmaril.Numeric.Timestamp (Ticks)

private theorem openLeaf_eq {limits : Snapshot.Limits} {input : Bytes} {ordinal : Nat}
    {selection : Selection} (read : openLeaf limits input ordinal = .ok selection) :
    Leaf.openLeaf limits input ordinal = .ok selection.val := by
  unfold openLeaf at read
  split at read
  · contradiction
  · rename_i bound opened
    split at read
    · cases read
      exact opened
    · contradiction

private theorem requiredLevels {bound : Leaf.Bound} (admitted : bound.ModernRequired) :
    bound.levels = ⟨0, 0⟩ := by
  obtain ⟨required, _, _, _, opened⟩ := admitted
  have boundRead := (Leaf.openLeaf_sound opened).2
  have ⟨_, _, _, _, _, annotation, levels⟩ := Leaf.bind_sound boundRead
  have ⟨physical, children⟩ := (Timestamp.readMetadata_selects annotation).2.1.2
  simpa [Timestamp.Page.leafLevels?, required, physical, children.1] using levels.symm

theorem openLeaf_sound {limits : Snapshot.Limits} {input : Bytes} {ordinal : Nat}
    {selection : Selection} (read : openLeaf limits input ordinal = .ok selection) :
    Leaf.openLeaf limits input ordinal = .ok selection.val ∧
      Snapshot.check (Failure := Unit) limits input = .ok selection.val.snapshot ∧
      selection.val.ordinal = ordinal ∧
      selection.val.snapshot.metadata.schema[ordinal]? = some selection.val.binding.leaf ∧
      Timestamp.readMetadata limits.footer ordinal
        (Leaf.Internal.metadataBytes selection.val.snapshot) = .ok selection.val.binding ∧
      selection.val.binding.leaf.repetition = some .required ∧ selection.val.levels = ⟨0, 0⟩ := by
  have opened := openLeaf_eq read
  obtain ⟨snapshot, bound⟩ := Leaf.openLeaf_sound opened
  obtain ⟨_, ordinalEq, _, _, schema, annotation, _⟩ := Leaf.bind_sound bound
  exact ⟨opened, snapshot, ordinalEq, schema, annotation, selection.property.1,
    requiredLevels selection.property⟩

private theorem plainWire_noNull {limits : ScalarPage.Limits} {bound : Leaf.Bound}
    {frame : Parquet.Page.Frame} {slots : List (Option Int64)} (levels : bound.levels = ⟨0, 0⟩)
    (page : Leaf.ScalarDispatch.PlainWire limits bound 7 frame slots) : none ∉ slots := by
  obtain ⟨_, params, layout, prepared, _, _, _, _, _, _, parameters, _, validated, wire, _, mask, _⟩ := page
  have schema : params.schema = ⟨0, 0⟩ := (Timestamp.Page.parameters_sound parameters).2.1.trans levels
  have required : layout = .required := by
    unfold ScalarPage.validate ScalarPage.validateFor at validated
    simp [schema, FlatPage.LevelSchema.layout?] at validated
    split_ifs at validated; cases validated; rfl
  subst layout
  have ⟨definitions, maskRead⟩ :
      ∃ definitions, FlatPage.readMask .required params.numValues limits.levels definitions = .ok prepared.mask := by
    cases version : params.version with
    | v1 =>
      rw [ScalarPage.PreparedWire, version] at wire
      obtain ⟨_, _, _, sections, _, _, read, _⟩ := wire
      exact ⟨sections.definitions, read⟩
    | v2 =>
      rw [ScalarPage.PreparedWire, version] at wire
      obtain ⟨_, _, _, _, _, _, definitions, _, _, _, read, _, _⟩ := wire
      exact ⟨definitions, read⟩
  have all := (FlatPage.readMask_ok_iff.mp maskRead).2.2.2.2
  intro missing
  have absent : false ∈ prepared.mask := mask ▸ List.mem_map_of_mem missing
  simp [all] at absent

private theorem pages_noNull {limits : ScalarPage.Limits} {bound : Leaf.Bound}
    (levels : bound.levels = ⟨0, 0⟩) {frames : List Parquet.Page.Frame} {pages : List (List (Option Int64))}
    (wire : List.Forall₂ (Leaf.ScalarDispatch.PlainWire limits bound 7) frames pages) :
    none ∉ pages.flatten := by
  induction wire with
  | nil => simp
  | cons page _ ih => simpa [List.mem_append, plainWire_noNull levels page] using ih

theorem readGroup_wire {limits : Leaf.Limits} {selection : Selection} {index : Nat}
    {slots : Leaf.Slots selection.val} (read : readGroup limits selection index = .ok slots) :
    ∃ group pages,
      Leaf.ScalarDispatch.checkGroupWith limits selection.val (.lz4RawRequiredPlain selection.property)
        index = .ok group ∧
      group.chunk.column.metadata.codec = 7 ∧
      group.chunk.column.metadata.dictionaryPageOffset = none ∧
      group.chunk.column.metadata.indexPageOffset = none ∧
      List.Forall₂ (Leaf.ScalarDispatch.PlainWire limits.page selection.val 7) group.frames pages ∧
      slots = pages.flatten.map (Option.map selection.val.binding.descriptor.decode) ∧
      slots.map (Option.map Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
      none ∉ slots ∧ slots.length = group.chunk.group.numRows.toNat := by
  have admission {chunk : Leaf.Chunk}
      (selected : (Leaf.ScalarDispatch.Profile.lz4RawRequiredPlain selection.property).selectChunk limits index =
        .ok chunk) :
      chunk.column.metadata.codec = 7 ∧
        Leaf.ChunkEncoding.plain.admitsMetadata chunk.column.metadata chunk.group.numRows = true := by
    obtain ⟨_, _, _, _, _, codec, encodings, _, _, _⟩ := Leaf.selectRequiredLz4RawChunk_sound selected
    exact ⟨codec, encodings⟩
  obtain ⟨group, pages, checked, codec, dictionary, pageIndex, wire, mapped, ticks, size⟩ :=
    Leaf.Lz4Raw.readGroupWith_wire admission read
  refine ⟨group, pages, checked, codec, dictionary, pageIndex, wire, mapped, ticks, ?_, size⟩
  rw [mapped]
  intro missing
  obtain ⟨word, member, maps⟩ := List.mem_map.mp missing
  cases word with
  | none => exact pages_noNull (requiredLevels selection.property) wire member
  | some word => cases maps

theorem convert_readback {inputLimits : Leaf.Events.ToIpc.Limits} {outputLimits : Arrow.ObservationLimits}
    {input : Bytes} {ordinal : Nat} {wire : KBytes}
    (written : convert inputLimits outputLimits input ordinal = .ok wire) :
    ∃ selection, openLeaf inputLimits.snapshot input ordinal = .ok selection ∧
      let reference := Leaf.Events.referenceGroupsWith (readGroup inputLimits.leaf selection)
        (List.range selection.val.snapshot.groupCount)
      reference.2 = .eos ∧ ∃ result, Arrow.TimestampStream.read outputLimits.ipc wire = .ok result ∧
        result.binding = Leaf.Events.ToIpc.selectedBinding selection.val ∧
        result.binding.nullable = false ∧
        result.binding.metadata.unit = selection.val.binding.descriptor.unit.tickUnit ∧
        result.binding.metadata.timezone =
          (if selection.val.binding.descriptor.isAdjustedToUTC then some "UTC" else none) ∧
        result.batches.map Arrow.TimestampBatch.Writer.tickCounts =
          reference.1.map (List.map (Option.map Ticks.ticks)) := by
  cases opened : openBound inputLimits input ordinal with
  | error cause => simp [convert, opened, Bind.bind, Except.bind] at written
  | ok selection =>
    have bound := (Leaf.Events.ToIpc.openSelectionUsing_sound opened).1
    have emitted : Leaf.Events.ToIpc.emit outputLimits (readBound inputLimits.leaf selection) = .ok wire := by
      simpa [convert, opened, Bind.bind, Except.bind] using written
    obtain ⟨ended, result, read, binding, ticks⟩ := Leaf.Events.ToIpc.readBoundWith_readback emitted
    obtain ⟨_, nullable, unit, timezone, _⟩ := Leaf.Events.ToIpc.selectedBinding_exact selection.val
    have required := selection.property.1
    exact ⟨selection, bound, ended, result, read, binding, by simp [binding, nullable, required],
      binding ▸ unit, binding ▸ timezone, ticks⟩

end Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required
