module

public import Silmaril.Formats.Arrow.Dictionary.File.Many.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Many

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File (RecordBlock)
open Silmaril.Formats.Arrow.Dictionary.File.Many

private theorem descriptor_at {limits : File.Limits} {input : KBytes} {fields : List Dictionary.Field}
    {bases : Stream.Many.Bases} {descriptors : List FileBlock}
    (index : RecordIndex limits input fields bases descriptors)
    {n : Nat} {record : RecordBlock limits input} (selected : index.records[n]? = some record) :
    descriptors[n]? = some record.descriptor := by
  rw [← index.recordOrder, List.getElem?_map, selected]
  rfl

private theorem binding_lookup {bases : Stream.Many.Bases} {fields : List Dictionary.Field}
    {bindings : Stream.Many.Internal.Bindings} (matched : Stream.Many.BindingsMatch bases fields bindings)
    {field : Dictionary.Field} (member : field ∈ fields) : ∃ values, bases.lookup field.id = some values := by
  induction fields generalizing bindings with
  | nil => simp at member
  | cons first rest ih =>
    cases bindings with
    | nil => contradiction
    | cons binding bindings =>
      obtain ⟨bound, values⟩ := binding
      obtain ⟨_, found, tail⟩ := matched
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨values.toList, found⟩
      · exact ih tail later

private theorem decoded_lookup {limits : File.Limits} {input : KBytes}
    {blocks : List (BaseBlock limits input)} {bases : Stream.Many.Bases}
    (decoded : BasesDecoded blocks bases) {id : Int} {values : Stream.DictionaryValues}
    (found : bases.lookup id = some values) :
    ∃ base ∈ blocks, base.id = id ∧
      ∃ column, Stream.Internal.readColumn limits input
        (base.descriptor.offset + base.descriptor.metadataLength) base.block.message
        Stream.Internal.valueField = .ok column ∧ values = column.map Stream.utf8? := by
  induction decoded with
  | nil => contradiction
  | @cons base rest column tail decoded more ih =>
    by_cases same : id = base.id
    · subst id
      exact ⟨base, by simp, rfl, column, decoded, by simpa [List.lookup] using found.symm⟩
    · have different : (id == base.id) = false := beq_eq_false_iff_ne.mpr same
      have later := ih (by simpa [List.lookup, different] using found)
      obtain ⟨block, member, key, body⟩ := later
      exact ⟨block, List.mem_cons_of_mem _ member, key, body⟩

theorem base_lookup_exact {limits : File.Limits} {input : KBytes}
    {blocks : List (BaseBlock limits input)} {bases : Stream.Many.Bases} {id : Int}
    {values : Stream.DictionaryValues} (decoded : BasesDecoded blocks bases)
    (wf : input.wf = true) (found : bases.lookup id = some values) :
    ∃ base ∈ blocks,
      Stream.MessageWire limits input base.descriptor.offset (base.descriptor.metadataLength - 8)
        base.block.message ∧ base.block.message.bodyLength = base.descriptor.bodyLength ∧
      base.block.message.kind = .dictionary id false ∧
      ∃ column, Stream.ColumnWire input (base.descriptor.offset + base.descriptor.metadataLength)
        base.block.message Stream.Internal.valueField column ∧ values = column.map Stream.utf8? := by
  obtain ⟨base, member, key, column, read, exactValues⟩ := decoded_lookup decoded found
  exact ⟨base, member, base.block.wire wf, base.block.bodyLength, key ▸ base.kind, column,
    Stream.Internal.column_wire wf read, exactValues⟩

theorem base_exact {limits : File.Many.Limits} {input : KBytes} (index : Index limits input)
    {field : Dictionary.Field} (member : field ∈ index.footer.fields) :
    ∃ base ∈ index.baseBlocks, ∃ values,
      base.descriptor ∈ index.footer.dictionaries ∧
      Stream.MessageWire (narrow limits index.footer.fields.length) input base.descriptor.offset
        (base.descriptor.metadataLength - 8) base.block.message ∧
      base.block.message.bodyLength = base.descriptor.bodyLength ∧
      base.block.message.kind = .dictionary field.id false ∧
      index.bases.lookup field.id = some values ∧
      ∃ column, Stream.ColumnWire input (base.descriptor.offset + base.descriptor.metadataLength)
        base.block.message Stream.Internal.valueField column ∧ values = column.map Stream.utf8? := by
  obtain ⟨values, found⟩ := binding_lookup (Stream.Many.Internal.binding_match index.bindingRead) member
  obtain ⟨base, belongs, frame, bodyLength, kind, column⟩ :=
    base_lookup_exact index.decoded index.span.source found
  have descriptor : base.descriptor ∈ index.footer.dictionaries := by
    rw [← index.baseOrder]
    exact List.mem_map_of_mem belongs
  exact ⟨base, belongs, values, descriptor, frame, bodyLength, kind, found, column⟩

theorem readBatchAt_exact {limits : File.Limits} {input : KBytes} {fields : List Dictionary.Field}
    {bases : Stream.Many.Bases} {descriptors : List FileBlock}
    (index : RecordIndex limits input fields bases descriptors)
    {n : Nat} {batch : Stream.Many.Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ descriptors[n]? = some record.descriptor ∧
      Stream.MessageWire limits input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧
      record.block.message.kind = .record ∧
      Stream.Many.RecordWire input (record.descriptor.offset + record.descriptor.metadataLength)
        fields bases record.block.message batch := by
  unfold RecordIndex.readBatchAt at read
  cases selected : index.records[n]? with
  | none => simp [selected, Option.mapM, Pure.pure, Except.pure] at read
  | some record =>
    have decoded : Stream.Many.Internal.decodeRecord limits input
        (record.descriptor.offset + record.descriptor.metadataLength)
        fields index.bindings record.block.message = .ok batch := by
      simp only [selected, Option.mapM, RecordIndex.readRecord] at read
      cases raw : Stream.Many.Internal.decodeRecord limits input
        (record.descriptor.offset + record.descriptor.metadataLength)
        fields index.bindings record.block.message <;>
        simp_all [Except.mapError, Functor.map, Except.map]
    exact ⟨record, rfl, descriptor_at index selected, record.block.wire index.source,
      record.block.bodyLength, record.kind,
      Stream.Many.Internal.decode_record_wire index.source
        (Stream.Many.Internal.binding_match index.bindingRead) decoded⟩

theorem observe_failure {limits : File.Limits} {input : KBytes} {fields : List Dictionary.Field}
    {bases : Stream.Many.Bases} {descriptors : List FileBlock}
    (index : RecordIndex limits input fields bases descriptors)
    {error : BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, descriptors[n]? = some descriptor ∧ error.offset = descriptor.offset := by
  have same := (File.Internal.observePrefix_indexed index.readRecord index.records).2.2 error failed
  let n := index.observe.batches.length
  change index.records[n]?.mapM index.readRecord = .error error at same
  refine ⟨same, ?_⟩
  cases selected : index.records[n]? with
  | none => simp [selected, Option.mapM, Pure.pure, Except.pure] at same
  | some record =>
    refine ⟨record.descriptor, descriptor_at index selected, ?_⟩
    simp only [selected, Option.mapM, RecordIndex.readRecord] at same
    cases raw : Stream.Many.Internal.decodeRecord limits input
      (record.descriptor.offset + record.descriptor.metadataLength)
      fields index.bindings record.block.message <;>
      simp_all [Except.mapError, Functor.map, Except.map]
    exact (congrArg BatchError.offset same).symm

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Many
