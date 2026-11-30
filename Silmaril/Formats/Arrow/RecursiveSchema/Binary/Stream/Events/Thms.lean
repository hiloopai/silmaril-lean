module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.Defs
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.Wire
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms

@[expose] public section

namespace Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events

open Silmaril.Relational
open RecursiveSchema.Stream.Events (projectObservation)

/-- Ordered projection applies to the complete source prefix. The original
trace retains the Schema wire, cursor chain, and reached terminal outcome. -/
theorem readProjected_wire {limits : Limits} {input : KBytes}
    {selection : (source : Signature) → Scan.Projection source}
    {events : Σ source : Signature, Trace source}
    (accepted : readProjected limits input selection = .ok events) :
    ReadWire limits input selection events :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.projected accepted

theorem read_wire {limits : Limits} {input : KBytes} {events : Σ source : Signature, Trace source}
    (accepted : read limits input = .ok events) : ReadWire limits input Scan.Projection.id events := by
  apply readProjected_wire
  simpa [readProjected, RecursiveSchema.Stream.Events.project_id] using accepted

theorem readProjected_open_error {limits : Limits} {input : KBytes} {cause : RecursiveSchema.Error}
    (selection : (source : Signature) → Scan.Projection source)
    (original : Stream.readTrace limits input = .error cause) :
    readProjected limits input selection = .error (.schema cause) := by
  unfold readProjected RecursiveSchema.Stream.Events.project read
  split <;> simp_all [Except.map]

/-- A completed Events batch is the positional observation of the checked
original frame at the same ordinal, even for a zero-width view. -/
theorem ReadWire.batch_at {limits : Limits} {input : KBytes}
    {selection : (source : Signature) → Scan.Projection source}
    {events : Σ source : Signature, Trace source}
    (checked : ReadWire limits input selection events)
    {index : Nat} {event : Arrow.Events.Batch events.1 ValueFor}
    (found : events.2.batches[index]? = some event) :
    ∃ source record, Stream.readTrace limits input = .ok source ∧
      Stream.RecordWire limits source.schema input index record.offset record ∧
      eraseBatch event = projectObservation (selection (unprojected source)) record.observed :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.batch_at checked found

/-- A reached failure has its original cause and starts at the end of the
complete prefix. The prefix length is the same under every positional view. -/
theorem ReadWire.failure {limits : Limits} {input : KBytes}
    {selection : (source : Signature) → Scan.Projection source}
    {events : Σ source : Signature, Trace source} {ordinal offset : Nat} {cause : Stream.Cause}
    (checked : ReadWire limits input selection events)
    (failed : events.2.termination = .readError (.failed ordinal offset cause)) :
    ordinal = events.2.batches.length ∧
      ∃ source unspent, Stream.readTrace limits input = .ok source ∧
        source.terminal = .failed ordinal offset cause ∧
        offset = source.batches.foldl (fun _ record => record.next) source.schemaEnd ∧
        unspent + ordinal = limits.schema.ipc.batches ∧
        Stream.FailureWire limits source.schema input offset unspent cause :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.failure checked failed

theorem ReadWire.eos {limits : Limits} {input : KBytes}
    {selection : (source : Signature) → Scan.Projection source}
    {events : Σ source : Signature, Trace source}
    (checked : ReadWire limits input selection events)
    (ended : events.2.termination = .eos) :
    ∃ offset, EnvelopeWire limits.schema.ipc input.toList offset .eos ∧ offset + 8 = input.len :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.eos checked ended

end Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events
