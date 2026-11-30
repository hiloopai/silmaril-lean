module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal (BasePass Cursor forWidth readBases schemaWork)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem binding_match {bases : Many.Bases} {fields : List MixedField} {bindings : List Binding}
    (success : bindFields bases fields = .ok bindings) : BindingsMatch bases fields bindings := by
  induction fields generalizing bindings with
  | nil => cases success; trivial
  | cons field fields ih =>
    cases field with
    | int32 name nullable =>
      unfold bindFields at success
      cases tail : bindFields bases fields with
      | error cause => simp [tail, Except.map] at success
      | ok ready =>
        simp [tail, Except.map] at success
        subst bindings
        exact ih tail
    | dictionary field =>
      unfold bindFields at success
      cases found : bases.lookup field.id with
      | none => simp [found, throw] at success
      | some values =>
        simp only [found] at success
        obtain ⟨rest, tail, exactBindings⟩ := bind_ok success
        cases exactBindings
        exact ⟨rfl, by simpa only [List.toList_toArray] using found, ih tail⟩

private def Int32Columns : List Column → Prop
  | [] => True
  | column :: rest => column = (column.map int32?).map (Option.map Value.int32) ∧ Int32Columns rest

private theorem cells_int32 {bitmap values : KBytes} {indices : List Nat} {column : Column}
    (wire : Body.CellsWire (.int32 bitmap values) indices column) :
    column = (column.map int32?).map (Option.map Value.int32) := by
  induction indices generalizing column with
  | nil => cases column <;> first | rfl | contradiction
  | cons index rest ih =>
    cases column with
    | nil => contradiction
    | cons cell cells =>
      obtain ⟨valid, _, word, _, rfl⟩ := wire.1
      have tail := ih wire.2
      cases valid <;> simp [int32?, List.map_map, Function.comp_def] at tail ⊢ <;> exact tail

private theorem int32_buffers {body : KBytes} {descriptors rest : List Buffer} {buffers : Body.ColumnBuffers}
    (opened : Body.nextColumn body .int32 descriptors = some (buffers, rest)) :
    ∃ validity values, buffers = .int32 validity values := by
  cases descriptors with
  | nil => contradiction
  | cons first descriptors =>
    cases descriptors with
    | nil => contradiction
    | cons second later =>
      cases opened
      exact ⟨_, _, rfl⟩

private theorem columns_int32 {body : KBytes} {fields : List MixedField} {nodes : List FieldNode}
    {descriptors : List Buffer} {columns : List Column}
    (wire : Body.ColumnsWire body (fields.map MixedField.physical) nodes descriptors columns) :
    Int32Columns columns := by
  induction fields generalizing nodes descriptors columns with
  | nil =>
    cases nodes <;> cases descriptors <;> cases columns <;> first | trivial | contradiction
  | cons field fields ih =>
    cases nodes with
    | nil => cases columns <;> contradiction
    | cons node nodes =>
      cases columns with
      | nil => contradiction
      | cons column columns =>
        obtain ⟨buffers, rest, opened, first, tail⟩ := wire
        have physical : field.physical.type = .int32 := by cases field <;> rfl
        change Body.nextColumn body field.physical.type descriptors = some (buffers, rest) at opened
        rw [physical] at opened
        obtain ⟨_, _, rfl⟩ := int32_buffers opened
        exact ⟨cells_int32 first.2.2.1, ih tail⟩

private theorem route_wire {bases : Many.Bases} {fields : List MixedField} {bindings : List Binding}
    {columns : List Column} {batch : Mixed.Batch} (matched : BindingsMatch bases fields bindings)
    (typed : Int32Columns columns) (success : routeColumns bindings columns = .ok batch) :
    Routed bases fields columns batch := by
  induction fields generalizing bindings columns batch with
  | nil =>
    cases bindings with
    | cons => contradiction
    | nil => cases columns <;> cases success <;> trivial
  | cons field fields ih =>
    cases bindings with
    | nil => cases field <;> contradiction
    | cons binding bindings =>
      cases columns with
      | nil => contradiction
      | cons column columns =>
        unfold routeColumns at success
        obtain ⟨first, routed, success⟩ := bind_ok success
        obtain ⟨rest, later, exactBatch⟩ := bind_ok success
        cases exactBatch
        cases field with
        | int32 name nullable =>
          cases binding with
          | dictionary => contradiction
          | int32 =>
            cases routed
            exact ⟨typed.1, ih matched typed.2 later⟩
        | dictionary field =>
          cases binding with
          | int32 => contradiction
          | dictionary id entries =>
            obtain ⟨rfl, found, tail⟩ := matched
            dsimp only [routeColumn] at routed
            obtain ⟨values, expanded, exactColumn⟩ := bind_ok routed
            cases exactColumn
            refine ⟨entries.toList, found, typed.1, ?_, ih tail typed.2 later⟩
            have checked := mapError_ok expanded
            rw [← Array.toArray_toList (xs := entries)] at checked
            rw [← Stream.expand_reference, checked]
            rfl

private theorem next_record_wire {limits : Stream.Limits} {input : KBytes} {fields : List MixedField}
    {bases : Many.Bases} {bindings : List Binding} {fuel rows : Nat} {cursor : Cursor} {result : Option RecordStep}
    (wf : input.wf = true) (matched : BindingsMatch bases fields bindings)
    (success : nextRecord limits input (fields.map MixedField.physical) bases bindings fuel rows cursor = .ok result) :
    match result with
    | none => EnvelopeWire limits.ipc input.toList cursor.offset .eos
    | some accepted => fuel ≠ 0 ∧ RecordStepWire limits input fields bases cursor rows accepted := by
  unfold nextRecord at success
  obtain ⟨frame, opened, success⟩ := bind_ok success
  have wire := Many.Internal.next_record_frame_wire wf opened
  cases frame with
  | none => cases success; exact wire
  | some pair =>
    obtain ⟨size, message⟩ := pair
    obtain ⟨hasFuel, original, kind⟩ := wire
    dsimp only at success
    split at success
    · contradiction
    rename_i rowsBound
    split at success
    · contradiction
    rename_i workBound
    obtain ⟨columns, decoded, success⟩ := bind_ok success
    obtain ⟨batch, routed, success⟩ := bind_ok success
    cases success
    obtain ⟨body, length, bytes, fits, physical⟩ := Many.Internal.physical_columns_wire wf decoded
    exact ⟨hasFuel, size, message, original, kind,
      ⟨body, columns, length, bytes, fits, physical, route_wire matched (columns_int32 physical) routed⟩,
      Nat.le_of_not_gt rowsBound, rfl, Nat.le_of_not_gt workBound, rfl⟩

private theorem records_wire {limits : Stream.Limits} {input : KBytes} {fields : List MixedField}
    {bases : Many.Bases} {bindings : List Binding} (wf : input.wf = true)
    (matched : BindingsMatch bases fields bindings) (fuel rows : Nat) (cursor : Cursor) :
    let result := readRecords limits input (fields.map MixedField.physical) bases bindings fuel rows cursor
    RecordsWire limits input fields bases bindings fuel rows cursor result.1 result.2 := by
  dsimp only
  rw [readRecords]
  cases next : nextRecord limits input (fields.map MixedField.physical) bases bindings fuel rows cursor with
  | error cause => exact .failed next
  | ok result =>
    have original := next_record_wire wf matched next
    cases result with
    | none => exact .marker original
    | some accepted =>
      cases fuel with
      | zero => exact False.elim (original.1 rfl)
      | succ more =>
        exact .record original.2 (records_wire wf matched more accepted.rows accepted.next)
termination_by fuel

private theorem after_bases_wire {limits : Many.Limits} {input : KBytes} {fields : List MixedField}
    {pass : BasePass} (wf : input.wf = true) :
    let result := afterBases limits input fields pass
    AfterBasesWire limits input fields pass result.1 result.2 := by
  dsimp only [afterBases, AfterBasesWire]
  cases pass.failure with
  | some cause => exact ⟨rfl, rfl⟩
  | none =>
    cases prepared : prepare fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
    | error cause => exact ⟨rfl, rfl⟩
    | ok pair =>
      obtain ⟨bindings, next⟩ := pair
      dsimp only [prepare] at prepared
      split at prepared
      · contradiction
      obtain ⟨_, bound, same⟩ := bind_ok prepared
      cases same
      have matched := binding_match bound
      exact ⟨matched, records_wire wf matched _ _ _⟩

theorem open_schema_as_wire {α β : Type}
    {parse : Silmaril.Formats.Arrow.Limits → KBytes → Except Silmaril.Formats.Arrow.Error α}
    {fieldsOf : α → List β} {dictionaries : List β → List Dictionary.Field}
    {limits : Many.Limits} {input : KBytes} {schema : α} {cursor : Cursor}
    (opened : openSchemaAs parse fieldsOf dictionaries limits input = .ok (schema, cursor)) :
    input.len ≤ limits.stream.wireBytes ∧ input.wf = true ∧
    ((dictionaries (fieldsOf schema)).map (·.id)).Nodup ∧
    ∃ size, EnvelopeWire limits.stream.ipc input.toList 0 (.metadata size) ∧
      (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
      parse limits.stream.ipc (input.slice 8 size) = .ok schema ∧ schemaWork (fieldsOf schema).length ≤ limits.work ∧
      cursor = ⟨0, 8 + size, limits.work - schemaWork (fieldsOf schema).length⟩ := by
  unfold openSchemaAs at opened
  split at opened
  · contradiction
  obtain ⟨⟨size, parsed⟩, schemaRead, opened⟩ := bind_ok opened
  dsimp only at opened
  split at opened
  · contradiction
  rename_i work
  split at opened
  · rename_i distinct
    cases opened
    obtain ⟨budget, wf, envelope, bytes, schema⟩ := Stream.Internal.openWith_wire (mapError_ok schemaRead)
    exact ⟨budget, wf, distinct, size, envelope, bytes, schema, Nat.le_of_not_gt work, rfl⟩
  · contradiction

theorem open_schema_with_wire {α : Type} {parse : Silmaril.Formats.Arrow.Limits → KBytes → Except Silmaril.Formats.Arrow.Error (List α)}
    {dictionaries : List α → List Dictionary.Field} {limits : Many.Limits} {input : KBytes}
    {fields : List α} {cursor : Cursor}
    (opened : openSchemaWith parse dictionaries limits input = .ok (fields, cursor)) :
    input.len ≤ limits.stream.wireBytes ∧ input.wf = true ∧ ((dictionaries fields).map (·.id)).Nodup ∧
    ∃ size, EnvelopeWire limits.stream.ipc input.toList 0 (.metadata size) ∧
      (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
      parse limits.stream.ipc (input.slice 8 size) = .ok fields ∧ schemaWork fields.length ≤ limits.work ∧
      cursor = ⟨0, 8 + size, limits.work - schemaWork fields.length⟩ :=
  open_schema_as_wire (fieldsOf := id) opened

theorem read_wire {limits : Many.Limits} {input : KBytes} {trace : Mixed.Trace}
    (success : Mixed.read limits input = .ok trace) : TraceWire limits input trace := by
  unfold Mixed.read at success
  obtain ⟨⟨fields, cursor⟩, opened, success⟩ := bind_ok success
  cases success
  obtain ⟨budget, wf, distinct, size, envelope, bytes, schema, work, rfl⟩ :=
    open_schema_with_wire opened
  exact ⟨budget, wf, distinct, size, _, envelope, bytes, schema, work,
    Many.Internal.bases_wire wf _ _ _ _, rfl, after_bases_wire wf⟩

private theorem member_wire {limits : Stream.Limits} {input : KBytes} {fields : List MixedField}
    {bases : Many.Bases} {bindings : List Binding} {fuel rows : Nat} {cursor : Cursor}
    {batches : List Mixed.Batch} {stop : Many.Termination}
    (wire : RecordsWire limits input fields bases bindings fuel rows cursor batches stop)
    {batch : Mixed.Batch} (mem : batch ∈ batches) :
    ∃ offset size message, MessageWire limits input offset size message ∧ message.kind = .record ∧
      RecordWire input (offset + 8 + size) fields bases message batch := by
  induction wire with
  | failed => simp at mem
  | marker => simp at mem
  | record original _ ih =>
    rcases List.mem_cons.mp mem with same | later
    · subst batch
      obtain ⟨size, message, frame, kind, routed, _⟩ := original.frame
      exact ⟨_, size, message, frame, kind, routed⟩
    · exact ih later

theorem batch_uses_schema {limits : Many.Limits} {input : KBytes} {trace : Mixed.Trace}
    (wire : TraceWire limits input trace) {batch : Mixed.Batch} (mem : batch ∈ trace.batches) :
    ∃ offset size message,
      MessageWire (forWidth limits trace.fields.length) input offset size message ∧ message.kind = .record ∧
      RecordWire input (offset + 8 + size) trace.fields trace.bases message batch := by
  obtain ⟨_, _, _, _, _, _, _, bases, after⟩ := wire.schema
  unfold AfterBasesWire at after
  split at after
  · simp [after.1] at mem
  · dsimp only at after
    split at after
    · simp [after.1] at mem
    · rw [bases]
      exact member_wire after.2 mem

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed
