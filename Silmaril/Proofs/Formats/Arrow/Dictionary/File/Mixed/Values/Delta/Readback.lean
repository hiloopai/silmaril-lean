module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values (Bases CellHasType TypedColumn baseField)
open Silmaril.Formats.Arrow.Dictionary.File.Many.Delta (UpdateBlock)
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Internal (declarations)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta (lookup_append)

private theorem apply_lookup (active : Bases) (event : Update) (id : Int) :
    (applyUpdate active event).lookup id =
      if id = event.id then applyToId (active.lookup id) event else active.lookup id := by
  cases delta : event.delta
  · by_cases same : id = event.id
    · simp [applyUpdate, applyToId, delta, same]
    · simp [applyUpdate, delta, List.lookup, same, beq_eq_false_iff_ne.mpr same]
  · by_cases same : id = event.id <;> simp [applyUpdate, applyToId, delta, lookup_append, same]

private theorem fold_lookup (active : Bases) (events : List Update) (id : Int) :
    (events.foldl applyUpdate active).lookup id =
      (events.filter (·.id == id)).foldl applyToId (active.lookup id) := by
  induction events generalizing active with
  | nil => rfl
  | cons event rest ih =>
    simp only [List.foldl_cons]
    rw [ih, apply_lookup]
    by_cases same : id = event.id
    · simp [same]
    · simp [same, beq_eq_false_iff_ne.mpr (Ne.symm same)]

theorem replay_lookup (events : List Update) (id : Int) :
    (replay events).lookup id = (events.filter (·.id == id)).foldl applyToId none :=
  fold_lookup [] events id

theorem fold_appends (base : TypedColumn) (updates : List Update)
    (onlyDeltas : ∀ update ∈ updates, update.delta = true) :
    updates.foldl applyToId (some base) =
      some { base with cells := base.cells ++ updates.flatMap (·.values.cells) } := by
  induction updates generalizing base with
  | nil => cases base; simp
  | cons update rest ih =>
    have delta := onlyDeltas update (List.mem_cons_self ..)
    have remaining : ∀ next ∈ rest, Update.delta next = true := fun next member =>
      onlyDeltas next (List.mem_cons_of_mem _ member)
    simp only [List.foldl_cons, applyToId, delta, ite_true, Option.map_some]
    rw [ih _ remaining]
    simp only [List.flatMap_cons, List.append_assoc]

private theorem decoded_at {limits : File.Limits} {input : KBytes}
    {kinds : List (Int × FieldType)} {updates : List (UpdateBlock limits input)} {events : List Update}
    (wf : input.wf = true) (decoded : UpdatesDecoded kinds updates events)
    {n : Nat} {event : Update} (selected : events[n]? = some event) :
    ∃ block, updates[n]? = some block ∧ UpdateWire kinds block event := by
  induction decoded generalizing n with
  | nil => contradiction
  | @cons update rest kind values tail declared read suffix ih =>
    cases n with
    | zero =>
      have equal : ⟨update.id, update.delta, values⟩ = event :=
        Option.some.inj selected
      subst event
      obtain ⟨kindEq, body⟩ := Stream.Mixed.Values.Internal.read_base_wire wf read
      exact ⟨update, rfl, kindEq.symm ▸ declared, update.block.wire wf, update.block.bodyLength,
        update.kind, kindEq.symm ▸ body⟩
    | succ n =>
      obtain ⟨block, found, wire⟩ := ih selected
      exact ⟨block, found, wire⟩

theorem update_exact {limits : File.Mixed.Values.Delta.Limits} {input : KBytes}
    (index : Index limits input) {n : Nat} {event : Update} (selected : index.events[n]? = some event) :
    ∃ block, index.updates[n]? = some block ∧ index.footer.dictionaries[n]? = some block.descriptor ∧
      UpdateWire (declarations index.footer.fields) block event := by
  obtain ⟨block, found, wire⟩ := decoded_at index.span.source index.decoded selected
  refine ⟨block, found, ?_, wire⟩
  rw [← index.updateOrder, List.getElem?_map, found]
  rfl

private def ColumnOf (kinds : List (Int × FieldType)) (id : Int) (values : TypedColumn) : Prop :=
  kinds.lookup id = some values.kind ∧ ∀ cell ∈ values.cells, CellHasType values.kind cell

private theorem apply_typed {kinds : List (Int × FieldType)} {id : Int} {event : Update}
    {active : Option TypedColumn} {next : TypedColumn} (eventTyped : ColumnOf kinds id event.values)
    (activeTyped : ∀ previous, active = some previous → ColumnOf kinds id previous)
    (updated : applyToId active event = some next) : ColumnOf kinds id next := by
  cases delta : event.delta
  · have eq : event.values = next := by simpa [applyToId, delta] using updated
    exact eq ▸ eventTyped
  · cases active with
    | none => simp [applyToId, delta] at updated
    | some previous =>
      have eq : { previous with cells := previous.cells ++ event.values.cells } = next := by
        simpa [applyToId, delta] using updated
      subst next
      obtain ⟨declared, oldTyped⟩ := activeTyped previous rfl
      have same := Option.some.inj (eventTyped.1.symm.trans declared)
      refine ⟨declared, ?_⟩
      intro cell included
      rcases List.mem_append.mp included with old | added
      · exact oldTyped cell old
      · exact same ▸ eventTyped.2 cell added

private theorem fold_typed {kinds : List (Int × FieldType)} {id : Int}
    {events : List Update} {active : Option TypedColumn} {result : TypedColumn}
    (eventsTyped : ∀ event ∈ events, ColumnOf kinds id event.values)
    (activeTyped : ∀ previous, active = some previous → ColumnOf kinds id previous)
    (folded : events.foldl applyToId active = some result) : ColumnOf kinds id result := by
  induction events generalizing active with
  | nil => exact activeTyped result folded
  | cons event rest ih =>
    apply ih (fun update member => eventsTyped update (List.mem_cons_of_mem _ member)) _ folded
    exact fun next applied => apply_typed (eventsTyped event (List.mem_cons_self ..)) activeTyped applied

theorem replay_typed {kinds : List (Int × FieldType)} {events : List Update} {id : Int}
    {values : TypedColumn} (found : (replay events).lookup id = some values)
    (typed : ∀ update ∈ events, kinds.lookup update.id = some update.values.kind ∧
      ∀ cell ∈ update.values.cells, CellHasType update.values.kind cell) :
    kinds.lookup id = some values.kind ∧ ∀ cell ∈ values.cells, CellHasType values.kind cell := by
  rw [replay_lookup] at found
  apply fold_typed _ (by intro _ impossible; contradiction) found
  intro event member
  obtain ⟨inEvents, same⟩ := List.mem_filter.mp member
  have exactId : event.id = id := beq_iff_eq.mp same
  exact exactId ▸ typed event inEvents

theorem final_typed {limits : File.Mixed.Values.Delta.Limits} {input : KBytes} (index : Index limits input)
    {id : Int} {values : TypedColumn} (found : index.dictionaries.lookup id = some values) :
    (declarations index.footer.fields).lookup id = some values.kind ∧
      ∀ cell ∈ values.cells, CellHasType values.kind cell := by
  rw [index.final] at found
  apply replay_typed found
  intro event member
  obtain ⟨n, selected⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨_, _, _, wire⟩ := update_exact index selected
  exact ⟨wire.1, fun _ => Stream.Mixed.Values.base_column_typed wire.2.2.2.2⟩

theorem expanded_slot {base : Column} {indices : Stream.Mixed.Signed.Indices} {values : Column}
    (expanded : Stream.Mixed.Signed.referenceExpand base indices = some values)
    {row : Nat} {slot : Option Int} (selected : indices[row]? = some slot) :
    values[row]? = Stream.Mixed.Signed.referenceCell base slot := by
  induction indices generalizing row values with
  | nil => contradiction
  | cons index rest ih =>
    unfold Stream.Mixed.Signed.referenceExpand at expanded
    cases head : Stream.Mixed.Signed.referenceCell base index with
    | none => simp [List.mapM_cons, head, Bind.bind, Option.bind] at expanded
    | some cell =>
      cases tail : rest.mapM (Stream.Mixed.Signed.referenceCell base) with
      | none => simp [List.mapM_cons, head, tail, Bind.bind, Option.bind] at expanded
      | some cells =>
        simp only [List.mapM_cons, head, tail, Bind.bind, Option.bind, Pure.pure,
          Option.some.injEq] at expanded
        subst values
        cases row with
        | zero =>
          have eq : index = slot := Option.some.inj selected
          simpa [eq] using head.symm
        | succ row => exact ih tail selected

theorem readBatchAt_exact {limits : File.Mixed.Values.Delta.Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Stream.Mixed.Values.Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.recordIndex.records[n]? = some record ∧ index.footer.records[n]? = some record.descriptor ∧
      Stream.MessageWire (File.Many.narrow limits.many index.footer.fields.length) input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧ record.block.message.kind = .record ∧
      Stream.Mixed.Values.RecordWire input (record.descriptor.offset + record.descriptor.metadataLength)
        index.footer.fields (replay index.events) record.block.message batch := by
  obtain ⟨record, selected, descriptor, frame, size, kind, body, _, length, original, fits, columns⟩ :=
    index.recordIndex.readBatchAt_exact read
  exact ⟨record, selected, descriptor, frame, size, kind, body, length.trans size.symm,
    size.symm ▸ original, fits, index.final ▸ columns⟩

theorem dictionary_slot {limits : File.Mixed.Values.Delta.Limits} {input : KBytes} (index : Index limits input)
    {n position row : Nat} {batch : Stream.Mixed.Values.Batch} {field : Dictionary.Field} {kind : FieldType}
    {indexType : DictionaryIndexType} {indices : Stream.Mixed.Signed.Indices}
    {values : TypedColumn} {slot : Option Int}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values)) (slotAt : indices[row]? = some slot) :
    ∃ base, index.dictionaries.lookup field.id = some (TypedColumn.mk kind base) ∧ values.kind = kind ∧
      values.cells[row]? = Stream.Mixed.Signed.referenceCell base slot ∧
      (slot = none → values.cells[row]? = some none) ∧
      (∀ i : Int, slot = some i → 0 ≤ i → base[i.toNat]? = some none → values.cells[row]? = some none) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, wire, _⟩ := index.recordIndex.readBatchAt_field read fieldAt columnAt
  obtain ⟨_, _, cells, _, lookup, _, valueKind, expanded⟩ := wire
  have slotValue := expanded_slot expanded slotAt
  refine ⟨cells, lookup, valueKind, slotValue, ?_, ?_⟩
  · intro absent
    simpa [absent, Stream.Mixed.Signed.referenceCell] using slotValue
  · intro i live nonnegative nullCell
    rw [live] at slotValue
    exact slotValue.trans (Stream.Mixed.Values.Delta.null_routes nonnegative nullCell).2.1

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta
