module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.Defs
public import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithUncompressed.Thms
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.Thms
import Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw

public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw

open Silmaril.Relational
open Silmaril.Numeric.Timestamp (Ticks)
open Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2 (selectedCodec)

/-- The checked snapshot and the original footer annotation bind the same selected leaf. -/
theorem openLeaf_wire {limits : Snapshot.Limits} {input : Bytes} {ordinal : Nat} {selection : Selection}
    (opened : openLeaf limits input ordinal = .ok selection) :
    let bound := selection.val
    Snapshot.check (Failure := Unit) limits input = .ok bound.snapshot ∧
      bound.ordinal = ordinal ∧ bound.snapshot.metadata.schema[ordinal]? = some bound.binding.leaf ∧
      Timestamp.readMetadata limits.footer ordinal (Leaf.Internal.metadataBytes bound.snapshot) = .ok bound.binding :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.openLeaf_wire opened

/-- The codec belongs to the original selected column of this footer group. -/
theorem selectedCodec_original {bound : Bound} {index : Nat} {codec : Int}
    (selected : selectedCodec bound index = .ok codec) :
    ∃ group column, bound.snapshot.groupAt index = some group ∧
      group.columns[bound.ordinal - 1]? = some column ∧ column.metadata.codec = codec :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.selectedCodec_original selected

/-- A selected codec other than LZ4_RAW uses the strict predecessor with its own limits. -/
theorem readGroup_base_agrees {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {codec : Int} (selected : selectedCodec selection.val index = .ok codec)
    (other : codec ≠ Payload.Codec.lz4Raw.id) :
    readGroup limits leafLimits selection index =
      (WithUncompressed.readGroup limits.base leafLimits selection.val index).mapError .base :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.readGroup_base_agrees selected other

/-- A selected codec 7 retains the complete strict LZ4_RAW result. -/
theorem readGroup_lz4Raw_agrees {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} (selected : selectedCodec selection.val index = .ok Payload.Codec.lz4Raw.id) :
    readGroup limits leafLimits selection index =
      (readLz4RawGroup limits leafLimits selection index).mapError .lz4Raw :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.readGroup_lz4Raw_agrees selected

/-- An optional leaf uses the checked nullable reader and its own limits. -/
theorem readLz4RawGroup_optional_agrees {limits : Limits} {leafLimits : Leaf.Limits}
    {selection : Selection} {index : Nat} (optional : selection.val.ModernOptional) :
    readLz4RawGroup limits leafLimits selection index =
      Leaf.Lz4Raw.Dictionary.V2.readGroup limits.optionalLz4Raw leafLimits ⟨selection.val, optional⟩ index :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.readLz4RawGroup_optional_agrees optional

/-- A required leaf uses the checked required reader and its own limits. -/
theorem readLz4RawGroup_required_agrees {limits : Limits} {leafLimits : Leaf.Limits}
    {selection : Selection} {index : Nat} (required : selection.val.ModernRequired) :
    readLz4RawGroup limits leafLimits selection index =
      Leaf.Lz4Raw.Dictionary.V2.Required.readGroup limits.requiredLz4Raw leafLimits ⟨selection.val, required⟩ index :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.readLz4RawGroup_required_agrees required

/-- The chosen route retains the original selected codec and checked group result. -/
theorem readGroup_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {slots : Slots selection.val} (read : readGroup limits leafLimits selection index = .ok slots) :
    GroupWire limits leafLimits selection index slots :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.readGroup_wire read

/-- Events retain the original group index and exactly the preceding complete groups. -/
theorem trace_first_error {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {before after : List Nat} {index : Nat} {groups : List (Slots selection.val)} {cause : GroupError}
    (split : List.range selection.val.snapshot.groupCount = before ++ index :: after)
    (earlier : before.mapM (readGroup limits leafLimits selection) = .ok groups)
    (failed : readGroup limits leafLimits selection index = .error cause) :
    trace limits leafLimits selection =
      ⟨groups.map (AlignedColumns.ofRows ∘ Events.rows selection.val), .readError (.groupFailure index cause)⟩ :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.trace_first_error split earlier failed

/-- EOS retains the strict witnesses for every original group in footer order. -/
theorem trace_eos {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    (ended : (trace limits leafLimits selection).termination = .eos) :
    ∃ groups,
      List.Forall₂ (GroupWire limits leafLimits selection) (List.range selection.val.snapshot.groupCount) groups ∧
      trace limits leafLimits selection = ⟨groups.map (AlignedColumns.ofRows ∘ Events.rows selection.val), .eos⟩ :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.trace_eos ended

/-- A typed source failure precedes IPC writer admission. -/
theorem convert_first_error {limits : Limits} {inputLimits : Events.ToIpc.Limits}
    {output : Arrow.ObservationLimits} {input : Bytes} {ordinal index : Nat} {selection : Selection}
    {before after : List Nat} {groups : List (Slots selection.val)} {cause : GroupError}
    (opened : openBound inputLimits input ordinal = .ok selection)
    (split : List.range selection.val.snapshot.groupCount = before ++ index :: after)
    (earlier : before.mapM (readGroup limits inputLimits.leaf selection) = .ok groups)
    (failed : readGroup limits inputLimits.leaf selection index = .error cause) :
    convert limits inputLimits output input ordinal = .error (.source (.groupFailure index cause)) :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.convert_first_error opened split earlier failed

/-- The IPC stream preserves the bound descriptor and every completed group in footer order. -/
theorem convert_readback {limits : Limits} {inputLimits : Events.ToIpc.Limits}
    {output : Arrow.ObservationLimits} {input : Bytes} {ordinal : Nat} {wire : KBytes}
    (written : convert limits inputLimits output input ordinal = .ok wire) :
    ∃ selection groups, openBound inputLimits input ordinal = .ok selection ∧
      openLeaf inputLimits.snapshot input ordinal = .ok selection ∧
      List.Forall₂ (GroupWire limits inputLimits.leaf selection) (List.range selection.val.snapshot.groupCount) groups ∧
      trace limits inputLimits.leaf selection =
        ⟨groups.map (AlignedColumns.ofRows ∘ Events.rows selection.val), .eos⟩ ∧
      ∃ result, Arrow.TimestampStream.read output.ipc wire = .ok result ∧
        result.binding = Events.ToIpc.selectedBinding selection.val ∧
        result.batches.map Arrow.TimestampBatch.Writer.tickCounts =
          groups.map (List.map (Option.map Ticks.ticks)) :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.convert_readback written

/-- A strict LZ4_RAW page refusal keeps its original frame ordinal and byte offset. -/
theorem trace_lz4Raw_page_error {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {before after : List Nat} {index page offset : Nat} {groups : List (Slots selection.val)} {cause : DictionaryPageError}
    (selected : selectedCodec selection.val index = .ok Payload.Codec.lz4Raw.id)
    (split : List.range selection.val.snapshot.groupCount = before ++ index :: after)
    (earlier : before.mapM (readGroup limits leafLimits selection) = .ok groups)
    (failed : readLz4RawGroup limits leafLimits selection index = .error (.dictionaryPage page offset cause)) :
    trace limits leafLimits selection = ⟨groups.map (AlignedColumns.ofRows ∘ Events.rows selection.val),
      .readError (.groupFailure index (.lz4Raw (.dictionaryPage page offset cause)))⟩ := by
  apply trace_first_error split earlier
  rw [readGroup_lz4Raw_agrees selected, failed]
  rfl

end Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw
