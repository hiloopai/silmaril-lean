module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Defs
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Wire
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Thms

@[expose] public section

namespace Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream

theorem observer_sound : observer.Sound :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.observer_sound

theorem readTrace_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (read : readTrace limits input = .ok trace) : TraceWire limits input trace :=
  RecursiveSchema.Stream.readTraceWith_wire observer_sound read

theorem read_iff {limits : Limits} {input : KBytes} {trace : Trace} :
    read limits input = .ok trace ↔
      readTrace limits input = .ok trace ∧ ∃ ordinal offset, trace.terminal = .eos ordinal offset :=
  RecursiveSchema.Stream.readWith_iff

theorem readTrace_eos {limits : Limits} {input : KBytes} {trace : Trace} {ordinal offset : Nat}
    (read : readTrace limits input = .ok trace) (ended : trace.terminal = .eos ordinal offset) :
    ordinal = trace.batches.length ∧ EnvelopeWire limits.schema.ipc input.toList offset .eos ∧
      offset + 8 = input.len :=
  RecursiveSchema.Stream.readTraceWith_eos observer_sound read ended

theorem readTrace_failure {limits : Limits} {input : KBytes} {trace : Trace}
    {ordinal offset : Nat} {cause : Cause}
    (read : readTrace limits input = .ok trace) (failed : trace.terminal = .failed ordinal offset cause) :
    ordinal = trace.batches.length ∧ ∃ unspent, unspent + ordinal = limits.schema.ipc.batches ∧
      FailureWire limits trace.schema input offset unspent cause :=
  RecursiveSchema.Stream.readTraceWith_failure observer_sound read failed

end Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream
