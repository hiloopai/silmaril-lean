module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open File.Mixed.Values.Zstd.Delta
open File.Mixed.Values.Zstd.Delta.Internal (codec profile PlannedUpdate UpdatesDecoded readUpdate)
open File.Mixed.Values.Zstd (BodyWire)
open File.Mixed.Values.Zstd.Internal (Allowance PlannedRecord)
open File.Mixed.Values.Delta (Update replay applyToId)
open File.Many (narrow)
open Stream.Mixed.Values (Batch CellHasType TypedColumn baseField bufferIndex)
open Stream.Mixed.Values.Compressed.Internal (layoutFields)
open Stream.Mixed.Signed (Indices IndexCellWireWith referenceCell)
open BodyCompression (ExpandedBuffer)

private theorem expand_sound (limits : File.Mixed.Values.Zstd.Delta.Limits) :
    File.Mixed.Values.Compressed.ExpandSound (profile limits) (BodyWire (codec limits)) :=
  File.Mixed.Values.Zstd.Internal.expand_sound (codec limits)

private theorem decoded_at {limits : File.Mixed.Values.Zstd.Delta.Limits} {frameLimits : File.Limits}
    {input : KBytes} {kinds : List (Int × FieldType)} {plans : List (PlannedUpdate limits kinds frameLimits input)}
    {events : List Update} (source : input.wf = true) (decoded : UpdatesDecoded limits plans events)
    {n : Nat} {event : Update} (selected : events[n]? = some event) :
    ∃ plan, plans[n]? = some plan ∧ UpdateWire limits plan event := by
  induction decoded generalizing n with
  | nil => contradiction
  | @cons plan rest values tail read _ ih =>
    cases n with
    | zero =>
      have equal : ⟨plan.original.id, plan.original.delta, values⟩ = event := Option.some.inj selected
      subst event
      obtain ⟨kind, logical, expanded, typed⟩ :=
        File.Mixed.Values.Compressed.dictionary_wire (expand_sound limits) source read
      have ⟨frame, extent⟩ := File.Mixed.Values.Zstd.block_exact plan.original.block source
      exact ⟨plan, rfl, kind.symm ▸ plan.declared, frame, extent, plan.original.kind,
        logical, kind.symm ▸ expanded, kind.symm ▸ typed⟩
    | succ n =>
      obtain ⟨plan, atPlan, wire⟩ := ih selected
      exact ⟨plan, atPlan, wire⟩

theorem update_exact {limits : File.Mixed.Values.Zstd.Delta.Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {event : Update} (selected : index.events[n]? = some event) :
    ∃ plan, index.updates[n]? = some plan ∧ index.footer.dictionaries[n]? = some plan.original.descriptor ∧
      UpdateWire limits plan event := by
  obtain ⟨plan, found, wire⟩ := decoded_at index.opened.span.source index.decoded selected
  refine ⟨plan, found, ?_, wire⟩
  rw [← index.updateOrder, List.getElem?_map, found]
  rfl

theorem final_typed {limits : File.Mixed.Values.Zstd.Delta.Limits} {input : KBytes} (index : Index limits input)
    {id : Int} {values : TypedColumn} (found : index.dictionaries.lookup id = some values) :
    (File.Mixed.Values.Internal.declarations index.footer.fields).lookup id = some values.kind ∧
      ∀ cell ∈ values.cells, CellHasType values.kind cell := by
  rw [index.final] at found
  apply File.Mixed.Values.Delta.replay_typed found
  intro update member
  obtain ⟨n, selected⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨_, _, _, declared, _, _, _, logical, _, _, _, _, layout, wire⟩ := update_exact index selected
  exact ⟨declared, fun _ => Stream.Mixed.Values.cells_typed_using update.values.kind
    ExpandedBuffer.bytes logical layout wire⟩

theorem readBatchAt_exact {limits : File.Mixed.Values.Zstd.Delta.Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.recordIndex.records[n]? = some record ∧
      index.footer.records[n]? = some record.original.descriptor ∧
      Stream.MessageWireUsing readZstdBatchMessage (narrow limits.typed.many index.footer.fields.length)
        input record.original.descriptor.offset (record.original.descriptor.metadataLength - 8)
        record.original.block.message ∧
      record.original.block.message.bodyLength = record.original.descriptor.bodyLength ∧
      record.original.block.message.kind = .record ∧
      File.Mixed.Values.Compressed.RecordIndex.Wire (BodyWire (codec limits)) index.recordIndex record batch := by
  obtain ⟨record, selected, descriptor, wire⟩ := File.Mixed.Values.Compressed.readBatchAt_exactUsing
    (expand_sound limits) index.recordIndex read
  have ⟨frame, extent⟩ := File.Mixed.Values.Zstd.block_exact record.original.block index.opened.span.source
  exact ⟨record, selected, descriptor, frame, extent, record.original.kind, wire⟩

theorem readBatchAt_slot {limits : File.Mixed.Values.Zstd.Delta.Limits} {input : KBytes} (index : Index limits input)
    {n position row : Nat} {batch : Batch} {field : Dictionary.Field} {kind : FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn} {slot : Option Int}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values)) (selected : indices[row]? = some slot) :
    ∃ (record : PlannedRecord (narrow limits.typed.many index.footer.fields.length) input)
      (allowance : Allowance) (logical : List ExpandedBuffer) (bitmap data : ExpandedBuffer) (cells : Column),
      index.footer.records[n]? = some record.original.descriptor ∧
      BodyWire (codec limits) input (layoutFields index.footer.fields) record.original.descriptor
        record.original.block.message allowance logical ∧
      (logical.drop (bufferIndex index.footer.fields position)).take 2 = [bitmap, data] ∧
      (replay index.events).lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith indexType.signed indexType.width bitmap.bytes data.bytes row slot ∧
      values.cells[row]? = referenceCell cells slot ∧
      (slot = none → values.cells[row]? = some none) ∧
      (∀ i : Int, slot = some i → 0 ≤ i → cells[i.toNat]? = some none → values.cells[row]? = some none) := by
  obtain ⟨record, allowance, logical, bitmap, data, cells, _, descriptor, body, buffers, lookup,
      indexWire, atValue, expanded⟩ := File.Mixed.Values.Compressed.readBatchAt_slotUsing
    (expand_sound limits)
    (File.Mixed.Values.Zstd.Internal.node_count (codec limits)) index.recordIndex read fieldAt columnAt selected
  have slotValue := atValue.trans expanded.symm
  refine ⟨record, allowance, logical, bitmap, data, cells, descriptor, body, buffers,
    index.final ▸ lookup, indexWire, slotValue, ?_, ?_⟩
  · intro absent
    simpa [absent, referenceCell] using slotValue
  · intro i live nonnegative nullCell
    rw [live] at slotValue
    exact slotValue.trans (Stream.Mixed.Values.Delta.null_routes nonnegative nullCell).2.1

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta
