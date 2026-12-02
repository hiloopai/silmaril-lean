module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open File.Mixed.Values.Compressed.Delta
open File.Mixed.Values.Compressed.Delta.Internal (PlannedUpdate UpdatesDecoded readUpdate)
open File.Mixed.Values.Delta (Update replay applyToId)
open File.Many (narrow)
open Stream.Mixed.Values (Batch CellHasType TypedColumn baseField bufferIndex)
open Stream.Mixed.Values.Compressed.Internal (layoutFields)
open Stream.Mixed.Signed (Indices IndexCellWireWith referenceCell)

variable {α β ε : Type} {profile : File.Mixed.Values.Compressed.Profile α β ε}
  {bodyWire : File.Mixed.Values.Compressed.BodyRelation α β}

private theorem decoded_at {frameLimits : File.Limits}
    {input : KBytes} {kinds : List (Int × FieldType)} {plans : List (PlannedUpdate profile.parse α kinds frameLimits input)}
    {events : List Update} (sound : File.Mixed.Values.Compressed.ExpandSound profile bodyWire)
    (source : input.wf = true) (decoded : UpdatesDecoded profile plans events)
    {n : Nat} {event : Update} (selected : events[n]? = some event) :
    ∃ plan, plans[n]? = some plan ∧ UpdateWire profile bodyWire plan event := by
  induction decoded generalizing n with
  | nil => contradiction
  | @cons plan rest values tail read _ ih =>
    cases n with
    | zero =>
      have equal : ⟨plan.original.id, plan.original.delta, values⟩ = event := Option.some.inj selected
      subst event
      obtain ⟨kind, logical, expanded, typed⟩ :=
        File.Mixed.Values.Compressed.dictionary_wire sound source read
      exact ⟨plan, rfl, kind.symm ▸ plan.declared, plan.original.block.wireUsing source, plan.original.block.bodyLength, plan.original.kind,
        logical, kind.symm ▸ expanded, kind.symm ▸ typed⟩
    | succ n =>
      obtain ⟨plan, atPlan, wire⟩ := ih selected
      exact ⟨plan, atPlan, wire⟩

theorem update_exact {limits : File.Mixed.Values.Delta.Limits} {input : KBytes} (sound : File.Mixed.Values.Compressed.ExpandSound profile bodyWire) (index : Index profile limits input)
    {n : Nat} {event : Update} (selected : index.events[n]? = some event) :
    ∃ plan, index.updates[n]? = some plan ∧ index.footer.dictionaries[n]? = some plan.original.descriptor ∧
      UpdateWire profile bodyWire plan event := by
  obtain ⟨plan, found, wire⟩ := decoded_at sound index.opened.span.source index.decoded selected
  refine ⟨plan, found, ?_, wire⟩
  rw [← index.updateOrder, List.getElem?_map, found]
  rfl

theorem final_typed {limits : File.Mixed.Values.Delta.Limits} {input : KBytes} (sound : File.Mixed.Values.Compressed.ExpandSound profile bodyWire) (index : Index profile limits input)
    {id : Int} {values : TypedColumn} (found : index.dictionaries.lookup id = some values) :
    (File.Mixed.Values.Internal.declarations index.footer.fields).lookup id = some values.kind ∧
      ∀ cell ∈ values.cells, CellHasType values.kind cell := by
  rw [index.final] at found
  apply File.Mixed.Values.Delta.replay_typed found
  intro update member
  obtain ⟨n, selected⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨_, _, _, declared, _, _, _, logical, _, _, _, _, layout, wire⟩ := update_exact sound index selected
  exact ⟨declared, fun _ => Stream.Mixed.Values.cells_typed_using update.values.kind
    profile.bytes logical layout wire⟩

theorem readBatchAt_exact {limits : File.Mixed.Values.Delta.Limits} {input : KBytes} (sound : File.Mixed.Values.Compressed.ExpandSound profile bodyWire) (index : Index profile limits input)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.recordIndex.records[n]? = some record ∧
      index.footer.records[n]? = some record.original.descriptor ∧
      Stream.MessageWireUsing profile.parse (narrow limits.many index.footer.fields.length)
        input record.original.descriptor.offset (record.original.descriptor.metadataLength - 8)
        record.original.block.message ∧
      record.original.block.message.bodyLength = record.original.descriptor.bodyLength ∧
      record.original.block.message.kind = .record ∧
      File.Mixed.Values.Compressed.RecordIndex.Wire bodyWire index.recordIndex record batch := by
  obtain ⟨record, selected, descriptor, wire⟩ := File.Mixed.Values.Compressed.readBatchAt_exactUsing
    sound index.recordIndex read
  exact ⟨record, selected, descriptor, record.original.block.wireUsing index.opened.span.source,
    record.original.block.bodyLength, record.original.kind, wire⟩

theorem readBatchAt_slot {limits : File.Mixed.Values.Delta.Limits} {input : KBytes} (sound : File.Mixed.Values.Compressed.ExpandSound profile bodyWire) (nodes : File.Mixed.Values.Compressed.NodeCountSound bodyWire)
    (index : Index profile limits input)
    {n position row : Nat} {batch : Batch} {field : Dictionary.Field} {kind : FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn} {slot : Option Int}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values)) (selected : indices[row]? = some slot) :
    ∃ (record : File.Mixed.Values.Compressed.Internal.PlannedRecord profile.parse α ε (narrow limits.many index.footer.fields.length) input)
      (allowance : α) (logical : List β) (bitmap data : β) (cells : Column),
      index.footer.records[n]? = some record.original.descriptor ∧
      bodyWire input (layoutFields index.footer.fields) record.original.descriptor
        record.original.block.message allowance logical ∧
      (logical.drop (bufferIndex index.footer.fields position)).take 2 = [bitmap, data] ∧
      (replay index.events).lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith indexType.signed indexType.width (profile.bytes bitmap) (profile.bytes data) row slot ∧
      values.cells[row]? = referenceCell cells slot ∧
      (slot = none → values.cells[row]? = some none) ∧
      (∀ i : Int, slot = some i → 0 ≤ i → cells[i.toNat]? = some none → values.cells[row]? = some none) := by
  obtain ⟨record, allowance, logical, bitmap, data, cells, _, descriptor, body, buffers, lookup,
      indexWire, atValue, expanded⟩ := File.Mixed.Values.Compressed.readBatchAt_slotUsing
    sound nodes index.recordIndex read fieldAt columnAt selected
  have slotValue := atValue.trans expanded.symm
  refine ⟨record, allowance, logical, bitmap, data, cells, descriptor, body, buffers,
    index.final ▸ lookup, indexWire, slotValue, ?_, ?_⟩
  · intro absent
    simpa [absent, referenceCell] using slotValue
  · intro i live nonnegative nullCell
    rw [live] at slotValue
    exact slotValue.trans (Stream.Mixed.Values.Delta.null_routes nonnegative nullCell).2.1

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta
