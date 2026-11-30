module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.Defs
import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.ScalarAndDictionary.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.ToIpc.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Thms
import Batteries.Data.List.Lemmas
import Mathlib.Data.List.Forall2

public section

namespace Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain

open Silmaril.Formats Parquet Timestamp Silmaril.Relational
open Silmaril.Formats.Parquet.Timestamp.Leaf (Bound Slots)
open Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw (GroupError Error)
open Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2 (traceUsing emitUsing)
open Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain
open Silmaril.Numeric.Timestamp (Ticks)

private theorem bind_ok {α β ε : Type} {input : Except ε α}
    {next : α → Except ε β} {out : β} (h : (input >>= next) = .ok out) :
    ∃ value, input = .ok value ∧ next value = .ok out := by
  cases input with
  | error => contradiction
  | ok value => exact ⟨value, rfl, h⟩

private theorem checkPlainGroup_sound {leaf : Leaf.Limits} {bound : Bound}
    {profile : Leaf.ScalarDispatch.Profile bound} {index : Nat} {group : Leaf.ScalarDispatch.CheckedGroup}
    (read : checkPlainGroup leaf bound profile index = .ok group) :
    Leaf.ScalarDispatch.checkGroupWith leaf bound profile index = .ok group := by
  cases checked : Leaf.ScalarDispatch.checkGroupWith leaf bound profile index with
  | ok accepted => simpa [checkPlainGroup, checked] using read
  | error cause =>
    cases cause <;> simp [checkPlainGroup, checked] at read
    case framing cause =>
      cases selected : profile.selectChunk leaf index <;> simp [selected, Bind.bind, Except.bind] at read

private theorem plainProfile_original {selection : Selection} {profile : Leaf.ScalarDispatch.Profile selection.val}
    {leaf : Leaf.Limits} {index : Nat} {chunk : Leaf.Chunk}
    (profiled : plainProfile selection = .ok profile) (selected : profile.selectChunk leaf index = .ok chunk) :
    Leaf.ScalarAndDictionary.selectedColumn selection.val index = .ok chunk.column ∧
      chunk.column.metadata.codec = 7 ∧ Leaf.ChunkEncoding.plain.admitsMetadata chunk.column.metadata chunk.group.numRows = true := by
  by_cases optional : selection.val.binding.leaf.repetition = some .optional
  · simp [plainProfile, optional] at profiled
    subst profile
    obtain ⟨group, column, _, _, _, codec, metadata, _, _, _⟩ := Leaf.selectLz4RawChunk_sound selected
    exact ⟨Leaf.ScalarAndDictionary.selectedColumn_ok_iff.mpr ⟨_, group, column⟩, codec, metadata⟩
  · by_cases required : selection.val.binding.leaf.repetition = some .required
    · simp [plainProfile, required] at profiled
      subst profile
      obtain ⟨group, column, _, _, _, codec, metadata, _, _, _⟩ := Leaf.selectRequiredLz4RawChunk_sound selected
      exact ⟨Leaf.ScalarAndDictionary.selectedColumn_ok_iff.mpr ⟨_, group, column⟩, codec, metadata⟩
    · simp [plainProfile, optional, required] at profiled

theorem decodeV2Page_sound {limits : ScalarPage.Limits} {bound : Bound} {metadata : Footer.ColumnMetadata}
    {frame : Parquet.Page.Frame} {ordinal : Nat} {words : List (Option Int64)}
    (read : decodeV2Page limits bound metadata frame ordinal = .ok words) :
    (∃ header, frame.value.kind = .dataV2 header) ∧
      Leaf.ScalarDispatch.decodePage {} limits bound metadata.codec metadata.encodings frame ordinal = .ok words := by
  cases kind : frame.value.kind with
  | dataV2 header => exact ⟨⟨header, rfl⟩, by simpa [decodeV2Page, kind] using read⟩
  | dataV1 _ | dictionary _ | skipped _ => simp [decodeV2Page, kind] at read

theorem readPlainGroup_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {slots : Slots selection.val}
    (read : readPlainGroup limits leafLimits selection index = .ok slots) :
    PlainGroupWire limits leafLimits selection index slots := by
  unfold readPlainGroup at read
  obtain ⟨profile, profiled, read⟩ := bind_ok read
  obtain ⟨group, checked, read⟩ := bind_ok read
  obtain ⟨pages, decoded, returned⟩ := bind_ok read
  have checked := checkPlainGroup_sound checked
  have paired := List.mapM_eq_ok_iff_forall₂.mp decoded
  have plainPages := List.mapM_eq_ok_iff_forall₂.mpr
    (paired.imp fun _ _ next => (decodeV2Page_sound next).2)
  have versionPairs : List.Forall₂
      (fun (frame : Parquet.Page.Frame) (_ : List (Option Int64)) =>
        (∃ header, frame.value.kind = .dataV2 header) ∧ True) group.frames pages := by
    rw [← List.zipIdx_map_fst 0 group.frames, List.forall₂_map_left_iff]
    exact paired.imp fun _ _ next => ⟨(decodeV2Page_sound next).1, trivial⟩
  have versions := ((List.forall₂_and_left _ _).mp versionPairs).1
  have strict : Leaf.ScalarDispatch.readGroupWith {} (limits.plainLeaf leafLimits) selection.val profile index =
      .ok slots := by
    simpa [Leaf.ScalarDispatch.readGroupWith, checked, plainPages, Bind.bind, Except.bind] using returned
  have admission {chunk : Leaf.Chunk}
      (selected : profile.selectChunk (limits.plainLeaf leafLimits) index = .ok chunk) :
      chunk.column.metadata.codec = 7 ∧
        Leaf.ChunkEncoding.plain.admitsMetadata chunk.column.metadata chunk.group.numRows = true :=
    (plainProfile_original profiled selected).2
  obtain ⟨found, words, foundOk, codec, dictionary, _, wires, mapped, ticks, count⟩ :=
    Leaf.Lz4Raw.readGroupWith_wire admission strict
  have same := Except.ok.inj (foundOk.symm.trans checked)
  subst found
  have original := (plainProfile_original profiled (Leaf.ScalarDispatch.checkGroupWith_exact checked).1).1
  refine ⟨profile, group, words, profiled, checked, original, codec, dictionary, versions, wires, ?_, ticks, count⟩
  rw [mapped, List.map_map]
  exact List.map_congr_left fun word _ => by cases word <;> rfl

theorem readPlainGroup_first_page_error {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index ordinal : Nat} {profile : Leaf.ScalarDispatch.Profile selection.val}
    {group : Leaf.ScalarDispatch.CheckedGroup} {frame : Parquet.Page.Frame}
    {before after : List (Parquet.Page.Frame × Nat)} {outputs : List (List (Option Int64))} {cause : Leaf.Error}
    (profiled : plainProfile selection = .ok profile)
    (checked : checkPlainGroup (limits.plainLeaf leafLimits) selection.val profile index = .ok group)
    (split : group.frames.zipIdx = before ++ (frame, ordinal) :: after)
    (earlier : before.mapM (fun (item, i) =>
      decodeV2Page (limits.plainLeaf leafLimits).page selection.val group.chunk.column.metadata item i) = .ok outputs)
    (failed : decodeV2Page (limits.plainLeaf leafLimits).page selection.val group.chunk.column.metadata
      frame ordinal = .error cause) :
    readPlainGroup limits leafLimits selection index = .error cause := by
  simp [readPlainGroup, profiled, checked, split, earlier, failed, Bind.bind, Except.bind]

theorem readGroup_plain_agrees {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {column : Footer.ColumnChunk}
    (selected : Leaf.ScalarAndDictionary.selectedColumn selection.val index = .ok column)
    (plain : usesPlain column.metadata = true) :
    readGroup limits leafLimits selection index = (readPlainGroup limits leafLimits selection index).mapError .lz4Raw := by
  simp [readGroup, selected, plain, Except.mapError, Bind.bind, Except.bind]

theorem readGroup_existing_agrees {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {column : Footer.ColumnChunk}
    (selected : Leaf.ScalarAndDictionary.selectedColumn selection.val index = .ok column)
    (other : usesPlain column.metadata = false) :
    readGroup limits leafLimits selection index =
      Leaf.MixedCodec.V2.WithLz4Raw.readGroup limits.existing leafLimits selection index := by
  simp [readGroup, selected, other, Except.mapError, Bind.bind, Except.bind]

theorem readGroup_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {slots : Slots selection.val} (read : readGroup limits leafLimits selection index = .ok slots) :
    GroupWire limits leafLimits selection index slots := by
  cases selected : Leaf.ScalarAndDictionary.selectedColumn selection.val index with
  | error cause => simp [readGroup, selected, Bind.bind, Except.bind, Except.mapError] at read
  | ok column =>
    cases plain : usesPlain column.metadata with
    | false =>
      rw [readGroup_existing_agrees selected plain] at read
      exact .existing selected plain (Leaf.MixedCodec.V2.WithLz4Raw.readGroup_wire read)
    | true =>
      rw [readGroup_plain_agrees selected plain] at read
      cases decoded : readPlainGroup limits leafLimits selection index with
      | error cause => simp [decoded, Except.mapError] at read
      | ok observed =>
        simp [decoded, Except.mapError] at read
        subst slots
        exact .plain (readPlainGroup_wire decoded)

theorem trace_first_error {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {before after : List Nat} {index : Nat} {groups : List (Slots selection.val)} {cause : GroupError}
    (split : List.range selection.val.snapshot.groupCount = before ++ index :: after)
    (earlier : before.mapM (readGroup limits leafLimits selection) = .ok groups)
    (failed : readGroup limits leafLimits selection index = .error cause) :
    trace limits leafLimits selection =
      ⟨groups.map (AlignedColumns.ofRows ∘ Leaf.Events.rows selection.val), .readError (.groupFailure index cause)⟩ :=
  Leaf.MixedCodec.V2.traceUsing_first_error split earlier failed

theorem trace_eos {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    (ended : (trace limits leafLimits selection).termination = .eos) :
    ∃ groups,
      List.Forall₂ (GroupWire limits leafLimits selection) (List.range selection.val.snapshot.groupCount) groups ∧
      trace limits leafLimits selection = ⟨groups.map (AlignedColumns.ofRows ∘ Leaf.Events.rows selection.val), .eos⟩ := by
  obtain ⟨groups, decoded, events⟩ := Leaf.MixedCodec.V2.traceUsing_eos (by simpa only [trace] using ended)
  have witnesses := (List.mapM_eq_ok_iff_forall₂.mp decoded).imp fun _ _ read => readGroup_wire read
  exact ⟨groups, witnesses, events⟩

theorem convert_first_error {limits : Limits} {inputLimits : Leaf.Events.ToIpc.Limits}
    {output : Arrow.ObservationLimits} {input : Bytes} {ordinal index : Nat} {selection : Selection}
    {before after : List Nat} {groups : List (Slots selection.val)} {cause : GroupError}
    (opened : openBound inputLimits input ordinal = .ok selection)
    (split : List.range selection.val.snapshot.groupCount = before ++ index :: after)
    (earlier : before.mapM (readGroup limits inputLimits.leaf selection) = .ok groups)
    (failed : readGroup limits inputLimits.leaf selection index = .error cause) :
    convert limits inputLimits output input ordinal = .error (.source (.groupFailure index cause)) := by
  simp [convert, opened, trace_first_error split earlier failed, emitUsing, Except.mapError, Bind.bind, Except.bind]

theorem convert_readback {limits : Limits} {inputLimits : Leaf.Events.ToIpc.Limits}
    {output : Arrow.ObservationLimits} {input : Bytes} {ordinal : Nat} {wire : KBytes}
    (written : convert limits inputLimits output input ordinal = .ok wire) :
    ∃ selection groups, openBound inputLimits input ordinal = .ok selection ∧
      openLeaf inputLimits.snapshot input ordinal = .ok selection ∧
      List.Forall₂ (GroupWire limits inputLimits.leaf selection) (List.range selection.val.snapshot.groupCount) groups ∧
      trace limits inputLimits.leaf selection =
        ⟨groups.map (AlignedColumns.ofRows ∘ Leaf.Events.rows selection.val), .eos⟩ ∧
      ∃ result, Arrow.TimestampStream.read output.ipc wire = .ok result ∧
        result.binding = Leaf.Events.ToIpc.selectedBinding selection.val ∧
        result.batches.map Arrow.TimestampBatch.Writer.tickCounts =
          groups.map (List.map (Option.map Ticks.ticks)) := by
  cases opened : openBound inputLimits input ordinal with
  | error cause => simp [convert, opened, Except.mapError, Bind.bind, Except.bind] at written
  | ok selection =>
    have modern := (Leaf.Events.ToIpc.openSelectionUsing_sound opened).1
    have emitted : emitUsing output selection.val (trace limits inputLimits.leaf selection)
        Error.source Error.closed Error.writer = .ok wire := by
      simpa [convert, opened, Except.mapError, Bind.bind, Except.bind] using written
    cases ended : (trace limits inputLimits.leaf selection).termination with
    | closed | closeError _ | readError _ => simp [emitUsing, ended] at emitted
    | eos =>
      obtain ⟨groups, witnesses, events⟩ := trace_eos ended
      exact ⟨selection, groups, rfl, modern, witnesses, events, Leaf.MixedCodec.V2.emitUsing_readback events emitted⟩

end Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain
