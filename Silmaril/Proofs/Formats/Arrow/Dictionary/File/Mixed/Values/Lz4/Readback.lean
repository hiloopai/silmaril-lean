module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Thms
import Silmaril.Formats.Arrow.Framing.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4

open Silmaril.Formats
open Silmaril.Formats.Arrow (Buffer Column FieldNode FileBlock Value)
open Silmaril.Formats.Arrow.Dictionary (BatchMessage DictionaryIndexType MixedValueField readLz4BatchMessage readMixedValueLz4Schema)
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame (Expanded)
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Internal
open Silmaril.Formats.Arrow.Dictionary.File.Many (narrow)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values (Bases Batch TypedColumn ObservedColumn
  arity baseField bufferIndex CellHasType ColumnWireUsing)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (Indices IndexCellWireWith referenceCell)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Internal (layoutFields bodyLimits workBeforeExpansion)

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

theorem schema_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    ∃ size, Arrow.readEnvelope limits.typed.file.ipc input 8 = .ok (.metadata size) ∧
      (input.slice 16 size).toList = (input.toList.drop 16).take size ∧
      readMixedValueLz4Schema limits.typed.file.ipc (input.slice 16 size) =
        .ok (index.footer.compressedBody, index.footer.fields) := by
  have checked := index.layout.schemaRead
  unfold Arrow.Dictionary.File.Internal.checkSchemaWith at checked
  cases opened : Arrow.readEnvelope limits.typed.file.ipc input 8 with
  | error cause => simp [opened, Except.mapError, Bind.bind, Except.bind] at checked
  | ok envelope =>
    cases envelope with
    | eos => simp [opened, Except.mapError, Bind.bind, Except.bind, throw] at checked
    | metadata size =>
      by_cases truncated : 16 + size + 8 > index.span.start
      · simp [opened, Except.mapError, Bind.bind, Except.bind, truncated, throw] at checked
      cases parsed : readMixedValueLz4Schema limits.typed.file.ipc (input.slice 16 size) with
      | error cause =>
        simp [opened, readSchema, parsed, Except.mapError, Bind.bind, Except.bind, truncated] at checked
      | ok schema =>
        obtain ⟨feature, fields⟩ := schema
        by_cases featureEq : feature = index.footer.compressedBody
        · by_cases fieldsEq : fields = index.footer.fields
          · exact ⟨size, rfl, Arrow.metadata_exact index.span.source opened,
              by simpa [featureEq, fieldsEq] using parsed⟩
          · simp [opened, readSchema, parsed, Except.mapError, Bind.bind, Except.bind, truncated, featureEq,
              fieldsEq, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at checked
        · simp [opened, readSchema, parsed, Except.mapError, Bind.bind, Except.bind, truncated, featureEq,
            throw, throwThe, MonadExceptOf.throw] at checked

theorem buffer_at {limits : Limits} {input : KBytes} {fields : List Arrow.Field}
    {frameLimits : Arrow.Dictionary.File.Limits} {descriptor : FileBlock}
    (block : Arrow.Dictionary.File.CheckedBlock frameLimits input descriptor readLz4BatchMessage)
    (source : input.wf = true) {allowance : Allowance} {logical : List Expanded}
    (wire : BodyWire limits input fields descriptor block.message allowance logical)
    {ordinal : Nat} {physical : Buffer} (selected : block.message.metadata.buffers[ordinal]? = some physical) :
    ∃ body buffer, logical[ordinal]? = some buffer ∧ buffer.plan.wire = physical ∧
      Arrow.BodyCompression.Lz4Frame.BufferWire
        (bodyLimits (streamLimits limits) (allowance.state descriptor)
          (workBeforeExpansion 0 (descriptor.metadataLength - 8) block.message)) body buffer ∧
      (body.slice physical.offset physical.length).toList =
        (input.toList.drop (descriptor.offset + descriptor.metadataLength + physical.offset)).take physical.length := by
  obtain ⟨body, buffer, found, plan, checked, bytes⟩ :=
    Arrow.Dictionary.Stream.Mixed.Values.Lz4.BodyWire.buffer_at wire selected
  have extent := block.metadataLength_atLeast source
  have offset : descriptor.offset + 8 + (descriptor.metadataLength - 8) =
      descriptor.offset + descriptor.metadataLength := by omega
  refine ⟨body, buffer, found, plan, checked, ?_⟩
  exact (show _ = (input.toList.drop
    (descriptor.offset + 8 + (descriptor.metadataLength - 8) + physical.offset)).take physical.length from
    bytes).trans (by rw [offset])

private theorem read_base_wire {limits : Limits} {frameLimits : Arrow.Dictionary.File.Limits}
    {input : KBytes} {kinds : List (Int × Arrow.FieldType)}
    {base : PlannedBase kinds frameLimits input} {values : TypedColumn}
    (source : input.wf = true) (read : readBase limits base = .ok values) : BaseWire limits base values := by
  unfold readBase at read
  dsimp only at read
  obtain ⟨logical, expanded, typed⟩ := bind_ok read
  have ⟨kind, body⟩ := Arrow.Dictionary.Stream.Mixed.Values.Lz4.Internal.decode_base_wire typed
  exact ⟨kind, logical, Arrow.Dictionary.Stream.Mixed.Values.Lz4.Internal.expand_body_wire source expanded, body⟩

private theorem decoded_lookup {limits : Limits} {frameLimits : Arrow.Dictionary.File.Limits}
    {input : KBytes} {kinds : List (Int × Arrow.FieldType)}
    {plans : List (PlannedBase kinds frameLimits input)} {bases : Bases} {id : Int} {values : TypedColumn}
    (decoded : BasesDecoded limits plans bases) (source : input.wf = true) (found : bases.lookup id = some values) :
    ∃ (n : Nat) (base : PlannedBase kinds frameLimits input), plans[n]? = some base ∧ base.original.id = id ∧ BaseWire limits base values := by
  induction decoded with
  | nil => contradiction
  | @cons base rest column tail read _ ih =>
    by_cases key : id = base.original.id
    · subst id
      have exactValue : column = values := by simpa [List.lookup_cons] using found
      subst values
      exact ⟨0, base, rfl, rfl, read_base_wire source read⟩
    · have different : (id == base.original.id) = false := beq_eq_false_iff_ne.mpr key
      obtain ⟨n, original, selected, exactId, wire⟩ :=
        ih (by simpa [List.lookup_cons, different] using found)
      exact ⟨n + 1, original, selected, exactId, wire⟩

theorem base_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {id : Int} {values : TypedColumn} (found : index.bases.lookup id = some values) :
    ∃ (n : Nat) (base : PlannedBase (Arrow.Dictionary.File.Mixed.Values.Internal.declarations index.footer.fields)
        (narrow limits.typed index.footer.fields.length) input), index.basePlans[n]? = some base ∧ index.footer.dictionaries[n]? = some base.original.descriptor ∧
      (Arrow.Dictionary.File.Mixed.Values.Internal.declarations index.footer.fields).lookup id = some values.kind ∧
      base.original.block.message.kind = .dictionary id false ∧ BaseWire limits base values := by
  obtain ⟨n, base, selected, exactId, wire⟩ := decoded_lookup index.decoded index.span.source found
  refine ⟨n, base, selected, ?_, ?_, exactId ▸ base.original.kind, wire⟩
  · rw [← index.baseOrder, List.getElem?_map, selected]
    rfl
  · rw [← exactId, wire.kind]
    exact base.declared

private theorem descriptor_at {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {record : PlannedRecord (narrow limits.typed index.footer.fields.length) input}
    (selected : index.records[n]? = some record) : index.footer.records[n]? = some record.original.descriptor := by
  rw [← index.recordOrder, List.getElem?_map, selected]
  rfl

private theorem read_record_wire {limits : Limits} {input : KBytes} (index : Index limits input)
    {record : PlannedRecord (narrow limits.typed index.footer.fields.length) input} {batch : Batch}
    (read : index.readRecord record = .ok batch) : RecordWire index record batch := by
  unfold Index.readRecord at read
  have read := mapError_ok read
  unfold decodeRecord at read
  dsimp only at read
  obtain ⟨allowance, admitted, read⟩ := bind_ok read
  obtain ⟨logical, expanded, typed⟩ := bind_ok read
  have columns := Arrow.Dictionary.Stream.Mixed.Values.Internal.columns_using_wire (mapError_ok typed)
  rw [index.bindings.property] at columns
  exact ⟨allowance, logical, admitted,
    Arrow.Dictionary.Stream.Mixed.Values.Lz4.Internal.expand_body_wire index.span.source expanded,
    columns⟩

theorem readBatchAt_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ index.footer.records[n]? = some record.original.descriptor ∧
      RecordWire index record batch := by
  unfold Index.readBatchAt at read
  cases selected : index.records[n]? with
  | none => simp [selected, Option.mapM, Pure.pure, Except.pure] at read
  | some record =>
    cases decoded : index.readRecord record with
    | error cause => simp [selected, decoded, Option.mapM, Functor.map, Except.map] at read
    | ok value =>
      have same : value = batch := by
        simpa [selected, decoded, Option.mapM, Functor.map, Except.map] using read
      subst value
      exact ⟨record, rfl, descriptor_at index selected, read_record_wire index decoded⟩

theorem readBatchAt_field {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position : Nat} {batch : Batch} {field : MixedValueField} {column : ObservedColumn}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some field) (columnAt : batch[position]? = some column) :
    ∃ (record : PlannedRecord (narrow limits.typed index.footer.fields.length) input)
      (allowance : Allowance) (logical : List Expanded) (node : FieldNode),
      index.footer.records[n]? = some record.original.descriptor ∧
      BodyWire limits input (layoutFields index.footer.fields) record.original.descriptor record.original.block.message
        allowance logical ∧ record.original.block.message.metadata.nodes[position]? = some node ∧
      ColumnWireUsing index.bases Expanded.bytes field node
        ((logical.drop (bufferIndex index.footer.fields position)).take (arity field)) column := by
  obtain ⟨record, _, atFooter, checked⟩ := readBatchAt_exact index read
  obtain ⟨allowance, logical, _, wire, columns⟩ := checked.body
  obtain ⟨_, _, _, fit, _⟩ := wire.original
  have fieldBound := List.getElem?_eq_some_iff.mp fieldAt |>.1
  have bound : position < record.original.block.message.metadata.nodes.length := by
    rw [fit.1]
    simpa only [layoutFields, Arrow.Dictionary.Stream.Mixed.Values.Compressed.Internal.layoutFields,
      List.length_map] using fieldBound
  have nodeAt := List.getElem?_eq_getElem bound
  exact ⟨record, allowance, logical, _, atFooter, wire, nodeAt, columns.field_at fieldAt nodeAt columnAt⟩

theorem readBatchAt_slot {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position row : Nat} {batch : Batch} {field : Arrow.Dictionary.Field} {kind : Arrow.FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn} {slot : Option Int}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values)) (selected : indices[row]? = some slot) :
    ∃ (record : PlannedRecord (narrow limits.typed index.footer.fields.length) input)
      (allowance : Allowance) (logical : List Expanded) (bitmap data : Expanded)
      (cells : Column) (output : Option Value),
      index.footer.records[n]? = some record.original.descriptor ∧
      BodyWire limits input (layoutFields index.footer.fields) record.original.descriptor record.original.block.message
        allowance logical ∧
      (logical.drop (bufferIndex index.footer.fields position)).take 2 = [bitmap, data] ∧
      index.bases.lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith indexType.signed indexType.width bitmap.bytes data.bytes row slot ∧
      values.cells[row]? = some output ∧ referenceCell cells slot = some output := by
  obtain ⟨record, allowance, logical, _, descriptor, body, _, column⟩ :=
    readBatchAt_field index read fieldAt columnAt
  obtain ⟨bitmap, data, cells, output, layout, lookup, indexWire, valueAt, expansion⟩ :=
    Arrow.Dictionary.Stream.Mixed.Values.Lz4.dictionary_slot column selected
  exact ⟨record, allowance, logical, bitmap, data, cells, output, descriptor, body, layout, lookup,
    indexWire, valueAt, expansion⟩

theorem dictionary_cells_typed {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position : Nat} {batch : Batch} {field : Arrow.Dictionary.Field} {kind : Arrow.FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values))
    {cell : Option Value} (member : cell ∈ values.cells) : CellHasType kind cell := by
  obtain ⟨_, _, _, _, _, _, _, column⟩ := readBatchAt_field index read fieldAt columnAt
  obtain ⟨_, _, cells, _, lookup, _, _, expanded⟩ := column
  obtain ⟨_, base, _, _, _, _, original⟩ := base_exact index lookup
  obtain ⟨logical, _, _, _, _, layout, cellsWire⟩ := original.body
  apply Arrow.Dictionary.Stream.Mixed.Values.expanded_cell_typed _ expanded member
  intro baseCell baseMember
  have typed := Arrow.Dictionary.Stream.Mixed.Values.cells_typed_using base.kind Expanded.bytes logical layout cellsWire
    baseMember
  have kindEq : kind = base.kind := original.kind
  exact kindEq.symm ▸ typed

private theorem record_failure_offset {limits : Limits} {input : KBytes} (index : Index limits input)
    {record : PlannedRecord (narrow limits.typed index.footer.fields.length) input} {err : BatchError}
    (read : index.readRecord record = .error err) : err.offset = record.original.descriptor.offset := by
  unfold Index.readRecord at read
  cases decoded : decodeRecord index record with
  | error cause =>
    simp only [decoded, Except.mapError, Except.error.injEq] at read
    subst err
    rfl
  | ok result => simp [decoded, Except.mapError] at read

theorem observe_failure {limits : Limits} {input : KBytes} (index : Index limits input)
    {err : BatchError} (failed : index.observe.failure = some err) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error err ∧
      ∃ descriptor, index.footer.records[n]? = some descriptor ∧ err.offset = descriptor.offset := by
  have indexed : index.readBatchAt index.observe.batches.length = .error err :=
    (Arrow.Dictionary.File.Internal.observePrefix_indexed index.readRecord index.records).2.2 err failed
  refine ⟨indexed, ?_⟩
  unfold Index.readBatchAt at indexed
  cases selected : index.records[index.observe.batches.length]? with
  | none => simp [selected, Option.mapM, Pure.pure, Except.pure] at indexed
  | some record =>
    have failedRecord : index.readRecord record = .error err := by
      cases decoded : index.readRecord record <;>
        simp_all [Option.mapM, Functor.map, Except.map]
    exact ⟨record.original.descriptor, descriptor_at index selected, record_failure_offset index failedRecord⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4
