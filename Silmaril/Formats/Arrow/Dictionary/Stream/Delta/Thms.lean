module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Delta.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Delta

/-- Appending entries preserves every previously successful interpretation. -/
theorem referenceExpand_append {dictionary added : DictionaryValues} {indices : Indices}
    {values : List (Option String)} (seen : referenceExpand dictionary indices = some values) :
    referenceExpand (dictionary ++ added) indices = some values :=
  Proofs.Formats.Arrow.Dictionary.Stream.Delta.referenceExpand_append seen

/-- The array append and lookup agree with the list-based reference. -/
theorem appendExpansion_reference (dictionary added : DictionaryValues) (indices : Indices)
    (row : Nat) :
    (Stream.Internal.expandFrom (dictionary.toArray ++ added) indices row).toOption =
      referenceExpand (dictionary ++ added) indices :=
  Proofs.Formats.Arrow.Dictionary.Stream.Delta.appendExpansion_reference dictionary added indices row

/-- Every completed event comes from its original frame. The first refusal or
exact EOS immediately follows the accepted prefix. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Delta.read_wire success

/-- Replay uses each record's current dictionary. The completed messages
determine the failure ordinal and respect cumulative entry and work limits. -/
theorem TraceWire.summary {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) :
    ReferencePrefix (trace.base.getD []) trace.events ∧
      trace.termination.AtOrdinal (trace.base.toList.length + trace.events.length) ∧
      entryCount (trace.base.getD []).length trace.events ≤ limits.stream.entries ∧
      (trace.base.getD []).length + appendWork (trace.base.getD []).length trace.events ≤
        limits.dictionaryWork :=
  Proofs.Formats.Arrow.Dictionary.Stream.Delta.trace_summary wire

theorem Internal.values_wire {limits : Limits} {input : KBytes} {bodyStart : Nat}
    {message : BatchMessage} {current work : Nat} {entries : DictionaryValues} (wf : input.wf = true)
    (success : Internal.readValues limits input bodyStart message current work = .ok entries) :
    ValuesWire limits input bodyStart message current work entries :=
  Proofs.Formats.Arrow.Dictionary.Stream.Delta.values_wire wf success

end Silmaril.Formats.Arrow.Dictionary.Stream.Delta
