module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Readback
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Thms
import Silmaril.Formats.Arrow.FileReader.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd

open Stream.Mixed.Values (Batch TypedColumn ObservedColumn arity bufferIndex CellHasType ColumnWireUsing)
open Stream.Mixed.Signed (Indices IndexCellWireWith referenceCell)
open Stream.Mixed.Values.Zstd.Internal (bodyLimits)
open Stream.Mixed.Values.Compressed.Internal (layoutFields workBeforeExpansion)
open BodyCompression (ExpandedBuffer)
open Many (narrow)
open _root_.Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Internal
  (Allowance PlannedBase PlannedRecord streamLimits)

theorem Internal.expand_sound (limits : Limits) :
    Compressed.ExpandSound (Internal.profile limits) (BodyWire limits) :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.expand_sound limits

theorem Internal.node_count (limits : Limits) :
    Compressed.NodeCountSound (BodyWire limits) :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.node_count limits

theorem Index.footer_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    (input.slice index.span.start index.span.length).toList =
      (input.toList.drop index.span.start).take index.span.length ∧
    readZstdMixedValueFileFooter limits.body.schemaNameBytes limits.typed.file.ipc (input.slice index.span.start index.span.length) =
      .ok index.footer :=
  ⟨index.span.bytes_exact, index.footerRead⟩

/-- The embedded Schema agrees with the footer's normalized fields and
compression feature. Its bytes come from the original opening message. -/
theorem Index.schema_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    ∃ size, readEnvelope limits.typed.file.ipc input 8 = .ok (.metadata size) ∧
      (input.slice 16 size).toList = (input.toList.drop 16).take size ∧
      Stream.Mixed.Values.Zstd.Internal.readNormalizedSchema limits.body.schemaNameBytes limits.typed.file.ipc (input.slice 16 size) =
        .ok (index.footer.compressedBody, index.footer.fields) :=
  Compressed.schema_exact index

theorem Index.block_order {limits : Limits} {input : KBytes} (index : Index limits input) :
    List.Pairwise (fun earlier later : FileBlock => earlier.endOffset ≤ later.offset)
      ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map Prod.snd) :=
  index.layout.fits.block_order

/-- The selected descriptor fixes both the original metadata slice
and the physical body length. -/
theorem block_exact {frameLimits : File.Limits} {input : KBytes} {descriptor : FileBlock}
    (block : CheckedBlock frameLimits input descriptor readZstdBatchMessage)
    (source : input.wf = true) :
    Stream.MessageWireUsing readZstdBatchMessage frameLimits input descriptor.offset
      (descriptor.metadataLength - 8) block.message ∧ block.message.bodyLength = descriptor.bodyLength :=
  ⟨block.wireUsing source, block.bodyLength⟩

/-- Connect the selected logical buffer to its checked original file
descriptor span, including the physical length word when present. -/
theorem BodyWire.buffer_at {limits : Limits} {input : KBytes} {fields : List Arrow.Field}
    {frameLimits : File.Limits} {descriptor : FileBlock}
    (block : CheckedBlock frameLimits input descriptor readZstdBatchMessage)
    (source : input.wf = true) {allowance : Allowance} {logical : List ExpandedBuffer}
    (wire : BodyWire limits input fields descriptor block.message allowance logical)
    {ordinal : Nat} {physical : Buffer} (selected : block.message.metadata.buffers[ordinal]? = some physical) :
    ∃ body buffer, logical[ordinal]? = some buffer ∧ buffer.plan.wire = physical ∧
      BodyCompression.BufferWire
        (bodyLimits (streamLimits limits) (allowance.state descriptor)
          (workBeforeExpansion 0 (descriptor.metadataLength - 8) block.message)) body buffer ∧
      (body.slice physical.offset physical.length).toList =
        (input.toList.drop (descriptor.offset + descriptor.metadataLength + physical.offset)).take physical.length :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.buffer_at block source wire selected

/-- ID lookup recovers its typed full base and original dictionary-footer ordinal. -/
theorem Index.base_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {id : Int} {values : TypedColumn} (found : index.bases.lookup id = some values) :
    ∃ (n : Nat) (base : PlannedBase (Values.Internal.declarations index.footer.fields)
        (narrow limits.typed index.footer.fields.length) input),
      index.basePlans[n]? = some base ∧ index.footer.dictionaries[n]? = some base.original.descriptor ∧
      (Values.Internal.declarations index.footer.fields).lookup id = some values.kind ∧
      base.original.block.message.kind = .dictionary id false ∧ BaseWire limits base values :=
  Compressed.base_exact (Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.expand_sound limits) index found

theorem Index.readBatchAt_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ index.footer.records[n]? = some record.original.descriptor ∧
      RecordWire index record batch :=
  Compressed.readBatchAt_exact (Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.expand_sound limits) index read

/-- Select the schema field's logical buffer window inside the chosen physical block. -/
theorem Index.readBatchAt_field {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position : Nat} {batch : Batch} {field : MixedValueField} {column : ObservedColumn}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some field) (columnAt : batch[position]? = some column) :
    ∃ (record : PlannedRecord (narrow limits.typed index.footer.fields.length) input)
      (allowance : Allowance) (logical : List ExpandedBuffer) (node : FieldNode),
      index.footer.records[n]? = some record.original.descriptor ∧
      BodyWire limits input (layoutFields index.footer.fields) record.original.descriptor record.original.block.message
        allowance logical ∧ record.original.block.message.metadata.nodes[position]? = some node ∧
      ColumnWireUsing index.bases ExpandedBuffer.bytes field node
        ((logical.drop (bufferIndex index.footer.fields position)).take (arity field)) column :=
  Compressed.readBatchAt_field (Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.expand_sound limits) (Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.node_count limits) index read fieldAt columnAt

/-- The full-width logical word and validity bit identify the optional index.
Its separate reference interpretation preserves both routes to a null cell. -/
theorem Index.readBatchAt_slot {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position row : Nat} {batch : Batch} {field : Field} {kind : Arrow.FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn} {slot : Option Int}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values)) (selected : indices[row]? = some slot) :
    ∃ (record : PlannedRecord (narrow limits.typed index.footer.fields.length) input)
      (allowance : Allowance) (logical : List ExpandedBuffer) (bitmap data : ExpandedBuffer)
      (cells : Column) (output : Option Value),
      index.footer.records[n]? = some record.original.descriptor ∧
      BodyWire limits input (layoutFields index.footer.fields) record.original.descriptor record.original.block.message
        allowance logical ∧
      (logical.drop (bufferIndex index.footer.fields position)).take 2 = [bitmap, data] ∧
      index.bases.lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith indexType.signed indexType.width bitmap.bytes data.bytes row slot ∧
      values.cells[row]? = some output ∧ referenceCell cells slot = some output :=
  Compressed.readBatchAt_slot (Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.expand_sound limits) (Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.node_count limits) index read fieldAt columnAt selected

theorem Index.dictionary_cells_typed {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position : Nat} {batch : Batch} {field : Field} {kind : Arrow.FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values))
    {cell : Option Value} (member : cell ∈ values.cells) : CellHasType kind cell :=
  Compressed.dictionary_cells_typed (Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.expand_sound limits) (Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.node_count limits) index read fieldAt columnAt member

theorem Index.observe_indexed {limits : Limits} {input : KBytes} (index : Index limits input) :
    (∀ n, n < index.observe.batches.length → index.readBatchAt n = .ok index.observe.batches[n]?) ∧
    (index.observe.failure = none → ∀ n, index.readBatchAt n = .ok index.observe.batches[n]?) := by
  have agreement := File.Internal.observePrefix_indexed index.readRecord index.records
  exact ⟨agreement.1, agreement.2.1⟩

/-- The sequential prefix length selects the same error and physical
descriptor as the independent indexed read of that footer ordinal. -/
theorem Index.observe_failure {limits : Limits} {input : KBytes} (index : Index limits input)
    {err : BatchError} (failed : index.observe.failure = some err) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error err ∧
      ∃ descriptor, index.footer.records[n]? = some descriptor ∧ err.offset = descriptor.offset :=
  Compressed.observe_failure index failed

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd
