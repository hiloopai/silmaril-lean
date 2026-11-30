module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.Defs
public import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.Thms
import Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain

public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain

open Silmaril.Relational
open Silmaril.Numeric.Timestamp (Ticks)

/-- The reached original frame is V2 and uses the exact shared scalar decoder. -/
theorem decodeV2Page_sound {limits : ScalarPage.Limits} {bound : Bound} {metadata : Footer.ColumnMetadata}
    {frame : Parquet.Page.Frame} {ordinal : Nat} {words : List (Option Int64)}
    (read : decodeV2Page limits bound metadata frame ordinal = .ok words) :
    (∃ header, frame.value.kind = .dataV2 header) ∧
      ScalarDispatch.decodePage {} limits bound metadata.codec metadata.encodings frame ordinal = .ok words :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.decodeV2Page_sound read

/-- The group retains the selected chunk and original V2 PLAIN pages, masks and signed ticks. -/
theorem readPlainGroup_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {slots : Slots selection.val}
    (read : readPlainGroup limits leafLimits selection index = .ok slots) :
    PlainGroupWire limits leafLimits selection index slots :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.readPlainGroup_wire read

/-- After group admission, the first failed page supplies its original indexed cause. -/
theorem readPlainGroup_first_page_error {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index ordinal : Nat} {profile : ScalarDispatch.Profile selection.val}
    {group : ScalarDispatch.CheckedGroup} {frame : Parquet.Page.Frame}
    {before after : List (Parquet.Page.Frame × Nat)} {outputs : List (List (Option Int64))} {cause : Leaf.Error}
    (profiled : plainProfile selection = .ok profile)
    (checked : checkPlainGroup (limits.plainLeaf leafLimits) selection.val profile index = .ok group)
    (split : group.frames.zipIdx = before ++ (frame, ordinal) :: after)
    (earlier : before.mapM (fun (item, i) =>
      decodeV2Page (limits.plainLeaf leafLimits).page selection.val group.chunk.column.metadata item i) = .ok outputs)
    (failed : decodeV2Page (limits.plainLeaf leafLimits).page selection.val group.chunk.column.metadata
      frame ordinal = .error cause) :
    readPlainGroup limits leafLimits selection index = .error cause :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.readPlainGroup_first_page_error profiled checked split earlier failed

/-- The original codec-7 column without a dictionary offset takes the strict V2 PLAIN branch. -/
theorem readGroup_plain_agrees {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {column : Footer.ColumnChunk}
    (selected : ScalarAndDictionary.selectedColumn selection.val index = .ok column)
    (plain : usesPlain column.metadata = true) :
    readGroup limits leafLimits selection index = (readPlainGroup limits leafLimits selection index).mapError .lz4Raw :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.readGroup_plain_agrees selected plain

/-- Other original columns use the existing reader with its own limits and errors. -/
theorem readGroup_existing_agrees {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {column : Footer.ColumnChunk}
    (selected : ScalarAndDictionary.selectedColumn selection.val index = .ok column)
    (other : usesPlain column.metadata = false) :
    readGroup limits leafLimits selection index =
      WithLz4Raw.readGroup limits.existing leafLimits selection index :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.readGroup_existing_agrees selected other

/-- A successful dispatch preserves the strictly checked original route. -/
theorem readGroup_wire {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {index : Nat} {slots : Slots selection.val} (read : readGroup limits leafLimits selection index = .ok slots) :
    GroupWire limits leafLimits selection index slots :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.readGroup_wire read

/-- Events retain the complete groups preceding the first original group failure. -/
theorem trace_first_error {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    {before after : List Nat} {index : Nat} {groups : List (Slots selection.val)} {cause : GroupError}
    (split : List.range selection.val.snapshot.groupCount = before ++ index :: after)
    (earlier : before.mapM (readGroup limits leafLimits selection) = .ok groups)
    (failed : readGroup limits leafLimits selection index = .error cause) :
    trace limits leafLimits selection =
      ⟨groups.map (AlignedColumns.ofRows ∘ Events.rows selection.val), .readError (.groupFailure index cause)⟩ :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.trace_first_error split earlier failed

/-- Source EOS retains all checked groups in original footer order. -/
theorem trace_eos {limits : Limits} {leafLimits : Leaf.Limits} {selection : Selection}
    (ended : (trace limits leafLimits selection).termination = .eos) :
    ∃ groups,
      List.Forall₂ (GroupWire limits leafLimits selection) (List.range selection.val.snapshot.groupCount) groups ∧
      trace limits leafLimits selection = ⟨groups.map (AlignedColumns.ofRows ∘ Events.rows selection.val), .eos⟩ :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.trace_eos ended

/-- The original source error precedes IPC writer admission. -/
theorem convert_first_error {limits : Limits} {inputLimits : Events.ToIpc.Limits}
    {output : Arrow.ObservationLimits} {input : Bytes} {ordinal index : Nat} {selection : Selection}
    {before after : List Nat} {groups : List (Slots selection.val)} {cause : GroupError}
    (opened : openBound inputLimits input ordinal = .ok selection)
    (split : List.range selection.val.snapshot.groupCount = before ++ index :: after)
    (earlier : before.mapM (readGroup limits inputLimits.leaf selection) = .ok groups)
    (failed : readGroup limits inputLimits.leaf selection index = .error cause) :
    convert limits inputLimits output input ordinal = .error (.source (.groupFailure index cause)) :=
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.convert_first_error opened split earlier failed

/-- IPC preserves the original selected descriptor and ordered signed nullable batches. -/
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
  Proofs.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.convert_readback written

end Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain
