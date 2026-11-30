module

public import Silmaril.Formats.Arrow.Dictionary.File.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms
import Silmaril.Formats.Arrow.Framing.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File

theorem block_wire {limits : File.Limits} {input : KBytes} {descriptor : FileBlock}
    (block : CheckedBlock limits input descriptor) (wf : input.wf = true) :
    Stream.MessageWire limits input descriptor.offset (descriptor.metadataLength - 8) block.message :=
  ⟨(readEnvelope_iff _ _ _ _ wf).mp block.envelope, metadata_exact wf block.envelope, block.metadata⟩

private theorem descriptor_at {limits : File.Limits} {input : KBytes}
    {field : Dictionary.Field} {descriptors : List FileBlock} (index : RecordIndex limits input field descriptors)
    {n : Nat} {record : RecordBlock limits input} (atOrdinal : index.records[n]? = some record) :
    descriptors[n]? = some record.descriptor := by
  rw [← index.recordOrder, List.getElem?_map, atOrdinal]
  rfl

theorem readBatchAt_exact {limits : File.Limits} {input : KBytes}
    {field : Dictionary.Field} {descriptors : List FileBlock} (index : RecordIndex limits input field descriptors)
    {n : Nat} {batch : Stream.Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ descriptors[n]? = some record.descriptor ∧
      record.block.message.kind = .record ∧
      Stream.MessageWire limits input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧
      (∃ column, Stream.ColumnWire input (record.descriptor.offset + record.descriptor.metadataLength)
        record.block.message (Stream.Internal.indexField field) column ∧
        batch.indices = column.map Stream.int32?) ∧
      batch.indices.length = record.block.message.metadata.rowCount ∧
      Stream.referenceExpand index.dictionary.toList batch.indices = some batch.values := by
  unfold RecordIndex.readBatchAt at read
  cases atOrdinal : index.records[n]? with
  | none => simp [atOrdinal, Option.mapM, Pure.pure, Except.pure] at read
  | some record =>
    have decoded : Stream.Internal.readRecord limits input
        (record.descriptor.offset + record.descriptor.metadataLength)
        field index.dictionary limits.totalRows record.block.message = .ok batch := by
      simp only [atOrdinal, Option.mapM, RecordIndex.readRecord] at read
      cases raw : Stream.Internal.readRecord limits input
        (record.descriptor.offset + record.descriptor.metadataLength)
        field index.dictionary limits.totalRows record.block.message <;>
        simp_all [Except.mapError, Functor.map, Except.map]
    rw [← Array.toArray_toList (xs := index.dictionary)] at decoded
    obtain ⟨_, indices, expansion⟩ := Stream.Internal.record_wire index.source decoded
    obtain ⟨column, wire, indicesEq⟩ := indices
    exact ⟨record, rfl, descriptor_at index atOrdinal, record.kind,
      block_wire record.block index.source, record.block.bodyLength, ⟨column, wire, indicesEq⟩,
      by rw [indicesEq, List.length_map, wire.length], expansion⟩

private theorem observeRecords_indexed {α : Type} (read : α → Except BatchError Stream.Batch)
    (records : List α) :
    let observed := Internal.observeRecords read records
    (∀ n : Nat, n < observed.batches.length → records[n]?.mapM read = .ok observed.batches[n]?) ∧
    (observed.failure = none → ∀ n : Nat, records[n]?.mapM read = .ok observed.batches[n]?) ∧
    ∀ error, observed.failure = some error → records[observed.batches.length]?.mapM read = .error error := by
  induction records with
  | nil => simp [Internal.observeRecords, Option.mapM, Pure.pure, Except.pure]
  | cons record rest ih =>
    cases decoded : read record with
    | error cause =>
      simp [Internal.observeRecords, decoded, Option.mapM, Functor.map, Except.map]
    | ok batch =>
      simp only [Internal.observeRecords, decoded, List.length_cons]
      refine ⟨?_, ?_, ?_⟩
      · intro n bound
        cases n with
        | zero => simp [Option.mapM, decoded, Functor.map, Except.map]
        | succ n => exact ih.1 n (Nat.lt_of_succ_lt_succ bound)
      · intro complete n
        cases n with
        | zero => simp [Option.mapM, decoded, Functor.map, Except.map]
        | succ n => exact ih.2.1 complete n
      · intro error failed
        exact ih.2.2 error failed

theorem observe_indexed {limits : File.Limits} {input : KBytes}
    {field : Dictionary.Field} {descriptors : List FileBlock} (index : RecordIndex limits input field descriptors) :
    (∀ n, n < index.observe.batches.length →
      index.readBatchAt n = .ok index.observe.batches[n]?) ∧
    (index.observe.failure = none → ∀ n, index.readBatchAt n = .ok index.observe.batches[n]?) := by
  have ordered := observeRecords_indexed index.readRecord index.records
  exact ⟨ordered.1, ordered.2.1⟩

theorem observe_failure {limits : File.Limits} {input : KBytes}
    {field : Dictionary.Field} {descriptors : List FileBlock} (index : RecordIndex limits input field descriptors)
    {error : BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, descriptors[n]? = some descriptor ∧ error.offset = descriptor.offset := by
  have same := (observeRecords_indexed index.readRecord index.records).2.2 error failed
  let n := index.observe.batches.length
  change index.records[n]?.mapM index.readRecord = .error error at same
  refine ⟨same, ?_⟩
  cases atOrdinal : index.records[n]? with
  | none => simp [atOrdinal, Option.mapM, Pure.pure, Except.pure] at same
  | some record =>
    refine ⟨record.descriptor, descriptor_at index atOrdinal, ?_⟩
    simp only [atOrdinal, Option.mapM, RecordIndex.readRecord] at same
    cases raw : Stream.Internal.readRecord limits input
      (record.descriptor.offset + record.descriptor.metadataLength)
      field index.dictionary limits.totalRows record.block.message <;>
      simp_all [Except.mapError, Functor.map, Except.map]
    exact (congrArg BatchError.offset same).symm

end Silmaril.Proofs.Formats.Arrow.Dictionary.File
