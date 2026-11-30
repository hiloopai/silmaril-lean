module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Replacement.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Replacement

theorem Update.apply_toList (update : Update) (current : Array (Option String)) (entries : DictionaryValues) :
    (update.apply current entries).toList = update.values current.toList entries :=
  Proofs.Formats.Arrow.Dictionary.Stream.Replacement.apply_toList update current entries

/-- At a record event, its generation and expansion are determined by the
dictionary updates strictly before it. Later events cannot change the result. -/
theorem generation_lookup {generation : Nat} {dictionary : DictionaryValues}
    {preceding following : List Event} {observed : Nat} {batch : Batch}
    (wire : ReferencePrefix generation dictionary (preceding ++ .record observed batch :: following)) :
    observed = (replay generation dictionary preceding).1 ∧
      referenceExpand (replay generation dictionary preceding).2 batch.indices = some batch.values :=
  Proofs.Formats.Arrow.Dictionary.Stream.Replacement.generation_lookup wire

/-- The emitted prefix follows the original frames and the terminal outcome
points to the first failed frame or the exact EOS marker. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Replacement.read_wire success

/-- The prefix has the reference interpretation, the failed ordinal counts
completed frames, and dictionary decode and work remain cumulative. -/
theorem TraceWire.summary {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) :
    ReferencePrefix 0 (trace.base.getD []) trace.events ∧
      trace.termination.AtOrdinal (trace.base.toList.length + trace.events.length) ∧
      (trace.base.getD []).length + decodedEntries trace.events ≤ limits.decodedEntries ∧
      (trace.base.getD []).length + dictionaryWork (trace.base.getD []).length trace.events ≤
        limits.dictionaryWork :=
  Proofs.Formats.Arrow.Dictionary.Stream.Replacement.trace_summary wire

theorem Internal.values_wire {limits : Limits} {input : KBytes} {bodyStart : Nat}
    {message : BatchMessage} {retained current decoded work : Nat} {entries : DictionaryValues}
    (wf : input.wf = true)
    (success : Internal.readValues limits input bodyStart message retained current decoded work = .ok entries) :
    ValuesWire limits input bodyStart message retained current decoded work entries :=
  Proofs.Formats.Arrow.Dictionary.Stream.Replacement.values_wire wf success

end Silmaril.Formats.Arrow.Dictionary.Stream.Replacement
