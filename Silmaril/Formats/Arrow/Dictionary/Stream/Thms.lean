module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream

/-- Array-backed expansion agrees with the list reference, including refusal
of invalid indices and the distinction between null and absent entries. -/
theorem expand_reference (dictionary : DictionaryValues) (indices : Indices) (row : Nat) :
    (Internal.expandFrom dictionary.toArray indices row).toOption = referenceExpand dictionary indices :=
  Proofs.Formats.Arrow.Dictionary.Stream.expand_reference dictionary indices row

/-- The complete prefix comes from contiguous original message/body spans.
Every record expands the indices read from its own body against the one
dictionary read from the opening DictionaryBatch. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.read_wire success

/-- The prefix respects the shared limits. A failure ordinal counts the
dictionary when present and every completed record, including empty records. -/
theorem TraceWire.summary {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) :
    trace.batches.length ≤ limits.ipc.batches ∧
      (trace.batches.map (·.indices.length)).sum ≤ limits.totalRows ∧
      trace.termination.AtOrdinal (trace.dictionary.toList.length + trace.batches.length) ∧
      ∀ batch ∈ trace.batches, ∃ dictionary, trace.dictionary = some dictionary ∧
        referenceExpand dictionary batch.indices = some batch.values :=
  Proofs.Formats.Arrow.Dictionary.Stream.trace_summary wire

namespace Internal

theorem openWith_wire {α : Type} {parse : Arrow.Limits → KBytes → Except Arrow.Error α}
    {limits : Limits} {input : KBytes} {size : Nat} {schema : α}
    (success : openWith parse limits input = .ok (size, schema)) :
    input.len ≤ limits.wireBytes ∧ input.wf = true ∧
    EnvelopeWire limits.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    parse limits.ipc (input.slice 8 size) = .ok schema :=
  Proofs.Formats.Arrow.Dictionary.Stream.openWith_wire success

theorem openSchemaFor_wire {replacement : Bool} {limits : Limits} {input : KBytes}
    {size : Nat} {field : Field}
    (success : openSchemaFor replacement limits input = .ok (size, field)) :
    SchemaWire limits input size field replacement :=
  Proofs.Formats.Arrow.Dictionary.Stream.openSchemaFor_wire success

theorem openSchema_wire {limits : Limits} {input : KBytes} {size : Nat} {field : Field}
    (success : openSchema limits input = .ok (size, field)) : SchemaWire limits input size field :=
  Proofs.Formats.Arrow.Dictionary.Stream.openSchema_wire success

theorem next_using_wire {parse : Arrow.Limits → KBytes → Except Arrow.Error BatchMessage}
    {limits : Limits} {input : KBytes} {offset size : Nat} {message : BatchMessage}
    (wf : input.wf = true) (success : readNextUsing parse limits input offset = .ok (some (size, message))) :
    MessageWireUsing parse limits input offset size message :=
  Proofs.Formats.Arrow.Dictionary.Stream.next_using_wire wf success

theorem eos_using_wire {parse : Arrow.Limits → KBytes → Except Arrow.Error BatchMessage}
    {limits : Limits} {input : KBytes} {offset : Nat}
    (wf : input.wf = true) (success : readNextUsing parse limits input offset = .ok none) :
    EnvelopeWire limits.ipc input.toList offset .eos :=
  Proofs.Formats.Arrow.Dictionary.Stream.eos_using_wire wf success

theorem next_wire {limits : Limits} {input : KBytes} {offset size : Nat} {message : BatchMessage}
    (wf : input.wf = true) (success : readNext limits input offset = .ok (some (size, message))) :
    MessageWire limits input offset size message :=
  Proofs.Formats.Arrow.Dictionary.Stream.next_wire wf success

theorem finish_wire {limits : Limits} {input : KBytes} {ordinal offset : Nat}
    (wf : input.wf = true) (success : readNext limits input offset = .ok none) :
    StopsAt limits input ordinal offset (finish input ordinal offset) :=
  Proofs.Formats.Arrow.Dictionary.Stream.finish_wire wf success

theorem column_using_wire {α : Type} {bytes : α → KBytes} {kind : Arrow.FieldType}
    {nodes : List FieldNode} {descriptors : List α} {column : Column}
    (success : readColumnUsing bytes kind nodes descriptors = .ok column) :
    ∃ node buffers, nodes = [node] ∧ Body.nextColumnUsing bytes kind descriptors = some (buffers, []) ∧
      Body.ColumnWire node buffers column :=
  Proofs.Formats.Arrow.Dictionary.Stream.column_using_wire success

theorem column_wire {limits : Limits} {input : KBytes} {offset : Nat}
    {message : BatchMessage} {field : Arrow.Field} {column : Column}
    (wf : input.wf = true) (success : readColumn limits input offset message field = .ok column) :
    ColumnWire input offset message field column :=
  Proofs.Formats.Arrow.Dictionary.Stream.column_wire wf success

theorem dictionary_wire {limits : Limits} {input : KBytes} {offset : Nat}
    {field : Field} {message : BatchMessage} {dictionary : DictionaryValues}
    (wf : input.wf = true)
    (success : readDictionary limits input offset field message = .ok dictionary) :
    message.kind = .dictionary field.id false ∧ message.metadata.rowCount ≤ limits.entries ∧
      ∃ column, ColumnWire input offset message valueField column ∧ dictionary = column.map utf8? :=
  Proofs.Formats.Arrow.Dictionary.Stream.dictionary_wire wf success

theorem record_wire {limits : Limits} {input : KBytes} {offset rows : Nat}
    {field : Field} {message : BatchMessage} {dictionary : DictionaryValues} {batch : Batch}
    (wf : input.wf = true)
    (success : readRecord limits input offset field dictionary.toArray rows message = .ok batch) :
    message.metadata.rowCount ≤ rows ∧
      (∃ column, ColumnWire input offset message (indexField field) column ∧
        batch.indices = column.map int32?) ∧
      referenceExpand dictionary batch.indices = some batch.values :=
  Proofs.Formats.Arrow.Dictionary.Stream.record_wire wf success

end Internal

theorem ColumnWire.length {input : KBytes} {offset : Nat} {message : BatchMessage}
    {field : Arrow.Field} {column : Column} (wire : ColumnWire input offset message field column) :
    column.length = message.metadata.rowCount :=
  Proofs.Formats.Arrow.Dictionary.Stream.column_length wire

end Silmaril.Formats.Arrow.Dictionary.Stream
