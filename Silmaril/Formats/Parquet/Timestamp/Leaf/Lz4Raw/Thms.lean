module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Defs
public import Silmaril.Formats.Parquet.Timestamp.Leaf.ScalarDispatch.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Events.Thms
import Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw

public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw

open Silmaril.Relational
open Silmaril.Numeric.Timestamp (Ticks)

theorem openLeaf_sound {limits : Snapshot.Limits} {input : Bytes} {ordinal : Nat}
    {selection : Selection} (read : openLeaf limits input ordinal = .ok selection) :
    Leaf.openLeaf limits input ordinal = .ok selection.val :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.openLeaf_sound read

theorem readGroupWith_wire {limits : Leaf.Limits} {bound : Leaf.Bound}
    {profile : ScalarDispatch.Profile bound} {index : Nat} {slots : Leaf.Slots bound}
    (admission : ∀ {chunk}, profile.selectChunk limits index = .ok chunk →
      chunk.column.metadata.codec = 7 ∧
      Leaf.ChunkEncoding.plain.admitsMetadata chunk.column.metadata chunk.group.numRows = true)
    (read : ScalarDispatch.readGroupWith {} limits bound profile index = .ok slots) :
    ∃ group pages,
      ScalarDispatch.checkGroupWith limits bound profile index = .ok group ∧
      group.chunk.column.metadata.codec = 7 ∧
      group.chunk.column.metadata.dictionaryPageOffset = none ∧
      group.chunk.column.metadata.indexPageOffset = none ∧
      List.Forall₂ (ScalarDispatch.PlainWire limits.page bound 7) group.frames pages ∧
      slots = pages.flatten.map (Option.map bound.binding.descriptor.decode) ∧
      slots.map (Option.map Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
      slots.length = group.chunk.group.numRows.toNat :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.readGroupWith_wire admission read

/-- Each original checked frame has PLAIN tag, stored CRC evidence and exact prepared
level and value extents. The returned ticks come from those ordered signed words. -/
theorem readGroup_wire {limits : Leaf.Limits} {selection : Selection}
    {index : Nat} {slots : Leaf.Slots selection.val}
    (read : readGroup limits selection index = .ok slots) :
    ∃ group pages,
      ScalarDispatch.checkGroupWith limits selection.val (.lz4RawPlain selection.property) index = .ok group ∧
      group.chunk.column.metadata.codec = 7 ∧
      group.chunk.column.metadata.dictionaryPageOffset = none ∧
      group.chunk.column.metadata.indexPageOffset = none ∧
      List.Forall₂ (ScalarDispatch.PlainWire limits.page selection.val 7) group.frames pages ∧
      slots = pages.flatten.map (Option.map selection.val.binding.descriptor.decode) ∧
      slots.map (Option.map Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
      slots.length = group.chunk.group.numRows.toNat :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.readGroup_wire read

theorem exactPayload_lz4Raw {storedSize expandedSize : Nat} {stored expanded : List UInt8}
    (wire : ScalarPage.ExactPayload storedSize expandedSize 7 stored expanded) :
    stored.length = storedSize ∧ expanded.length = expandedSize ∧
      ∃ block : Compression.Lz4Raw.Block,
        Compression.Lz4Raw.Wire stored block ∧ Compression.Lz4Raw.Denotes none [] block expanded :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.exactPayload_lz4Raw wire

/-- A false V2 flag makes the exact stored suffix the scalar input. -/
theorem exactPayload_v2Literal {storedSize expandedSize : Nat} {stored expanded : List UInt8}
    (wire : ScalarPage.ExactPayload storedSize expandedSize
      (ScalarPage.v2Codec 7 (some false)) stored expanded) : stored = expanded :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Lz4Raw.exactPayload_v2Literal wire

/-- After chunk framing and the row-count check, the first failed page supplies its original cause. -/
theorem readGroup_first_page_error {limits : Leaf.Limits} {selection : Selection} {index ordinal : Nat}
    {group : ScalarDispatch.CheckedGroup} {frame : Parquet.Page.Frame}
    {before after : List (Parquet.Page.Frame × Nat)}
    {outputs : List (List (Option Int64))} {cause : Leaf.Error}
    (checked : ScalarDispatch.checkGroupWith limits selection.val (.lz4RawPlain selection.property)
      index = .ok group)
    (split : group.frames.zipIdx = before ++ (frame, ordinal) :: after)
    (earlier : before.mapM (fun (item, i) => ScalarDispatch.decodePage {} limits.page selection.val
      group.chunk.column.metadata.codec group.chunk.column.metadata.encodings item i) = .ok outputs)
    (failed : ScalarDispatch.decodePage {} limits.page selection.val group.chunk.column.metadata.codec
      group.chunk.column.metadata.encodings frame ordinal = .error cause) :
    readGroup limits selection index = .error cause :=
  ScalarDispatch.readGroupWith_first_page_error checked split earlier failed

/-- One batch for each complete original group in footer order. -/
theorem readBound_reference (limits : Leaf.Limits) (selection : Selection) :
    let reference := Events.referenceGroupsWith (readGroup limits selection)
      (List.range selection.val.snapshot.groupCount)
    readBound limits selection = .ok ⟨Events.schema selection.val,
      ⟨reference.1.map (AlignedColumns.ofRows ∘ Events.rows selection.val), reference.2⟩⟩ :=
  Events.readBoundWith_reference selection.val (readGroup limits selection)

/-- A late error retains exactly the earlier complete groups. -/
theorem readAll_first_error {snapshot : Snapshot.Limits} {limits : Leaf.Limits} {input : Bytes}
    {ordinal index : Nat} {selection : Selection} {before after : List Nat}
    {groups : List (Leaf.Slots selection.val)} {cause : Leaf.Error}
    (opened : openLeaf snapshot input ordinal = .ok selection)
    (split : List.range selection.val.snapshot.groupCount = before ++ index :: after)
    (earlier : before.mapM (readGroup limits selection) = .ok groups)
    (failed : readGroup limits selection index = .error cause) :
    readAll snapshot limits input ordinal = .ok ⟨Events.schema selection.val,
      ⟨groups.map (AlignedColumns.ofRows ∘ Events.rows selection.val), .readError (.groupFailure index cause)⟩⟩ := by
  simpa [readAll, opened, readBound] using
    (Events.readBoundWith_first_error split earlier failed)

end Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw
