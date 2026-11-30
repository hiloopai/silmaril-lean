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

end Silmaril.Formats.Arrow.Dictionary.Stream
