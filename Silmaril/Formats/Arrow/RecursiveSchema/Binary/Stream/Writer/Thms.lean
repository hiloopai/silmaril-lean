module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Readback

@[expose] public section

namespace Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer

theorem agrees_exact {depth : Nat} {schema : Schema} {batches : List Observation} {trace : Stream.Trace}
    (same : agrees depth schema batches trace = true) :
    trace.schema = schema ∧ trace.batches.map RecursiveSchema.Stream.Completed.observed = batches :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.agrees_exact same

theorem serializeBatch_wire {limits : Limits} {schema : Schema} {batch : Observation} {frame : KBytes}
    (written : serializeBatch limits schema batch = .ok frame) : BatchWire limits schema batch frame :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.batch_wire written

theorem serialize_wire {limits : Limits} {schema : Schema} {batches : List Observation}
    {bytes : KBytes} (written : serialize limits schema batches = .ok bytes) :
    Construction limits schema batches bytes :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.serialize_wire written

/-- Every successful write has the original ordered declaration and exactly
one checked original frame per observation, followed by the exact EOS. -/
theorem emit_wire {limits : Limits} {schema : Schema} {batches : List Observation}
    {bytes : KBytes} (written : emit limits schema batches = .ok bytes) :
    Construction limits schema batches bytes ∧ Readback limits schema batches bytes :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.emit_wire written

end Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer
