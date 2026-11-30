module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many

/-- Completed bases and batches use contiguous original frames. Every
physical index column is interpreted by its schema ID in schema order.
The trace stops at the first failed step or exact EOS. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.read_wire success

theorem TraceWire.distinct_base_ids {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) : (trace.bases.map Prod.fst).Nodup :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.distinct_base_ids wire

/-- For distinct IDs the schema's lookup is independent of base arrival order. -/
theorem lookup_permuted {bases permuted : Bases} (distinct : (bases.map Prod.fst).Nodup)
    (permutation : bases.Perm permuted) (id : Int) : bases.lookup id = permuted.lookup id :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.lookup_permuted distinct permutation id

/-- Every completed batch comes from one body whose physical columns match
the schema order and expand through their declared IDs. -/
theorem TraceWire.batch_uses_schema_ids {limits : Limits} {input : KBytes} {trace : Trace}
    {batch : Batch} (wire : TraceWire limits input trace) (member : batch ∈ trace.batches) :
    ∃ offset size message,
      MessageWire (Internal.forWidth limits trace.fields.length) input offset size message ∧
      message.kind = .record ∧
      RecordWire input (offset + 8 + size) trace.fields trace.bases message batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.batch_uses_schema_ids wire member

namespace Internal

theorem open_schema_wire {limits : Limits} {input : KBytes} {fields : List Field}
    {cursor : Cursor} (opened : openSchema limits input = .ok (fields, cursor)) :
    input.len ≤ limits.stream.wireBytes ∧ input.wf = true ∧ (fields.map (·.id)).Nodup ∧
    ∃ size, EnvelopeWire limits.stream.ipc input.toList 0 (.metadata size) ∧
      (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
      readDictionaryFields limits.stream.ipc (input.slice 8 size) = .ok fields ∧
      schemaWork fields.length ≤ limits.work ∧
      cursor = ⟨0, 8 + size, limits.work - schemaWork fields.length⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.open_schema_wire opened

theorem bases_wire {limits : Stream.Limits} {input : KBytes} {fields : List Field}
    (wf : input.wf = true) (fuel entries : Nat) (cursor : Cursor) (seen : Bases) :
    BasesWire limits input fields fuel entries cursor seen
      (readBases limits input fields fuel entries cursor seen) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.bases_wire wf fuel entries cursor seen

theorem binding_match {bases : Bases} {fields : List Field} {bindings : Bindings}
    (success : bindFields bases fields = .ok bindings) : BindingsMatch bases fields bindings :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.binding_match success

theorem prepare_wire {fields : List Field} {bases : Bases} {cursor next : Cursor}
    {entriesUsed : Nat} {bindings : Bindings}
    (prepared : prepare fields bases cursor entriesUsed = .ok (bindings, next)) :
    BindingsMatch bases fields bindings :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.prepare_wire prepared

theorem physical_columns_wire {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {fields : List Arrow.Field} {message : BatchMessage} {columns : List Column}
    (wf : input.wf = true) (success : readPhysicalColumns limits input start fields message = .ok columns) :
    ∃ body : KBytes, body.len = message.bodyLength ∧
      body.toList = (input.toList.drop start).take message.bodyLength ∧
      message.metadata.Fits fields body.len ∧ Body.ColumnsWire body fields message.metadata.nodes
        message.metadata.buffers columns :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.physical_columns_wire wf success

theorem next_record_frame_using_wire {α : Type}
    {parse : Arrow.Limits → KBytes → Except Arrow.Error BatchMessage}
    {limits : Stream.Limits} {input : KBytes} {bases : List (Int × α)}
    {fuel : Nat} {cursor : Cursor} {result : Option (Nat × BatchMessage)}
    (wf : input.wf = true) (success : nextRecordFrame limits input bases fuel cursor
      (Stream.Internal.readNextUsing parse limits input) = .ok result) :
    match result with
    | none => EnvelopeWire limits.ipc input.toList cursor.offset .eos
    | some (size, message) =>
      fuel ≠ 0 ∧ MessageWireUsing parse limits input cursor.offset size message ∧ message.kind = .record :=
  by cases result <;> exact Proofs.Formats.Arrow.Dictionary.Stream.Many.next_record_frame_using_wire wf success

theorem next_record_frame_wire {α : Type} {limits : Stream.Limits} {input : KBytes}
    {bases : List (Int × α)} {fuel : Nat} {cursor : Cursor} {result : Option (Nat × BatchMessage)}
    (wf : input.wf = true) (success : nextRecordFrame limits input bases fuel cursor = .ok result) :
    match result with
    | none => EnvelopeWire limits.ipc input.toList cursor.offset .eos
    | some (size, message) =>
      fuel ≠ 0 ∧ MessageWire limits input cursor.offset size message ∧ message.kind = .record :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.next_record_frame_wire wf success

theorem decode_record_wire {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {fields : List Field} {bases : Bases} {bindings : Bindings} {message : BatchMessage} {batch : Batch}
    (wf : input.wf = true) (matched : BindingsMatch bases fields bindings)
    (success : decodeRecord limits input start fields bindings message = .ok batch) :
    RecordWire input start fields bases message batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.decode_record_wire wf matched success

theorem record_body_wire {limits : Stream.Limits} {input : KBytes} {fields : List Field}
    {bases : Bases} {bindings : Bindings} {cursor : Cursor} {rows size : Nat} {message : BatchMessage}
    {result : Option RecordStep} (wf : input.wf = true) (matched : BindingsMatch bases fields bindings)
    (wire : MessageWire limits input cursor.offset size message) (kind : message.kind = .record)
    (success : readRecordBody limits input fields bindings cursor rows size message = .ok result) :
    ∃ accepted, result = some accepted ∧ RecordStepWire limits input fields bases cursor rows accepted :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.record_body_wire wf matched wire kind success

theorem eos_wire {limits : Stream.Limits} {input : KBytes} {offset : Nat} (wf : input.wf = true)
    (success : Stream.Internal.readNext limits input offset = .ok none) :
    EnvelopeWire limits.ipc input.toList offset .eos :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.eos_wire wf success

end Internal

end Silmaril.Formats.Arrow.Dictionary.Stream.Many
