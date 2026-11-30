module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.Defs
import Silmaril.Formats.Parquet.Timestamp.Leaf.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithUncompressed.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.ToIpc.Thms
import Batteries.Data.List.Lemmas
import Mathlib.Data.List.Forall2

public section

namespace Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw

open Silmaril.Formats Parquet Timestamp Silmaril.Relational
open Silmaril.Formats.Parquet.Timestamp.Leaf (Bound Slots)
open Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2 (selectedCodec traceUsing emitUsing)
open Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw
open Silmaril.Numeric.Timestamp (Ticks)

theorem openLeaf_wire {limits : Snapshot.Limits} {input : Bytes} {ordinal : Nat} {selection : Selection}
    (opened : openLeaf limits input ordinal = .ok selection) :
    let bound := selection.val
    Snapshot.check (Failure := Unit) limits input = .ok bound.snapshot ∧
      bound.ordinal = ordinal ∧ bound.snapshot.metadata.schema[ordinal]? = some bound.binding.leaf ∧
      Timestamp.readMetadata limits.footer ordinal (Leaf.Internal.metadataBytes bound.snapshot) = .ok bound.binding := by
  have admitted : Leaf.openLeaf limits input ordinal = .ok selection.val := by
    unfold openLeaf at opened
    split at opened
    · contradiction
    · rename_i _ checked
      cases opened
      exact checked
  obtain ⟨snapshot, binding⟩ := Leaf.openLeaf_sound admitted
  obtain ⟨_, ordinalEq, _, _, schema, modern, _⟩ := Leaf.bind_sound binding
  exact ⟨snapshot, ordinalEq, schema, modern⟩

theorem selectedCodec_original {bound : Bound} {index : Nat} {codec : Int}
    (selected : selectedCodec bound index = .ok codec) :
    ∃ group column, bound.snapshot.groupAt index = some group ∧
      group.columns[bound.ordinal - 1]? = some column ∧ column.metadata.codec = codec := by
  cases groupRead : bound.snapshot.groupAt index with
  | none => simp [selectedCodec, groupRead] at selected
  | some group =>
    cases columnRead : group.columns[bound.ordinal - 1]? with
    | none => simp [selectedCodec, groupRead, columnRead] at selected
    | some column =>
      have codecEq : column.metadata.codec = codec := by
        simpa [selectedCodec, groupRead, columnRead, Bind.bind, Except.bind, pure, Except.pure] using selected
      exact ⟨group, column, rfl, columnRead, codecEq⟩

theorem readGroup_base_agrees {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {codec : Int} (selected : selectedCodec selection.val index = .ok codec)
    (other : codec ≠ Payload.Codec.lz4Raw.id) :
    readGroup limits leafLimits selection index =
      (Leaf.MixedCodec.V2.WithUncompressed.readGroup limits.base leafLimits selection.val index).mapError .base := by
  simp [readGroup, selected, other, Except.mapError, Bind.bind, Except.bind]

theorem readGroup_lz4Raw_agrees {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} (selected : selectedCodec selection.val index = .ok Payload.Codec.lz4Raw.id) :
    readGroup limits leafLimits selection index =
      (readLz4RawGroup limits leafLimits selection index).mapError .lz4Raw := by
  simp [readGroup, selected, Except.mapError, Bind.bind, Except.bind]

theorem readLz4RawGroup_optional_agrees {limits : Limits} {leafLimits : Leaf.Limits}
    {selection : Selection} {index : Nat} (optional : selection.val.ModernOptional) :
    readLz4RawGroup limits leafLimits selection index =
      Leaf.Lz4Raw.Dictionary.V2.readGroup limits.optionalLz4Raw leafLimits ⟨selection.val, optional⟩ index := by
  simp [readLz4RawGroup, optional.1]

theorem readLz4RawGroup_required_agrees {limits : Limits} {leafLimits : Leaf.Limits}
    {selection : Selection} {index : Nat} (required : selection.val.ModernRequired) :
    readLz4RawGroup limits leafLimits selection index =
      Leaf.Lz4Raw.Dictionary.V2.Required.readGroup limits.requiredLz4Raw leafLimits ⟨selection.val, required⟩ index := by
  simp [readLz4RawGroup, required.1]

private theorem unmap_ok {α ε δ : Type} {result : Except ε α} {tag : ε → δ} {value : α}
    (success : result.mapError tag = .ok value) : result = .ok value := by
  cases result <;> simp [Except.mapError] at success ⊢
  exact success

theorem readGroup_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {slots : Slots selection.val} (read : readGroup limits leafLimits selection index = .ok slots) :
    GroupWire limits leafLimits selection index slots := by
  cases selected : selectedCodec selection.val index with
  | error cause => simp [readGroup, selected, Bind.bind, Except.bind, Except.mapError] at read
  | ok codec =>
    by_cases lz4 : codec = Payload.Codec.lz4Raw.id
    · subst codec
      have decoded := unmap_ok ((readGroup_lz4Raw_agrees selected).symm ▸ read)
      by_cases optional : selection.val.binding.leaf.repetition = some .optional
      · have admitted : selection.val.ModernOptional := ⟨optional, selection.property⟩
        exact .optionalLz4Raw selected admitted ((readLz4RawGroup_optional_agrees admitted).symm ▸ decoded)
      · by_cases required : selection.val.binding.leaf.repetition = some .required
        · have admitted : selection.val.ModernRequired := ⟨required, selection.property⟩
          exact .requiredLz4Raw selected admitted ((readLz4RawGroup_required_agrees admitted).symm ▸ decoded)
        · simp [readLz4RawGroup, optional, required] at decoded
    · rw [readGroup_base_agrees selected lz4] at read
      exact .base selected lz4 (Leaf.MixedCodec.V2.WithUncompressed.readGroup_wire (unmap_ok read))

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

end Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw
