module

public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Defs

/-! Strict source admission for consumers that need the original IPC
failure and completed prefix before admitting a target. -/

namespace Silmaril.Formats.Arrow.RecursiveSchema.Stream.Import

@[expose] public section

inductive Error (K : Type := Wire.Kind) where
  | openError (original : RecursiveSchema.Error)
  | terminal (original : Trace K)
  deriving Repr

def admitTrace {K : Type} (decoded : Except RecursiveSchema.Error (Trace K)) : Except (Error K) (Trace K) :=
  match decoded with
  | .error cause => .error (.openError cause)
  | .ok source =>
    match source.terminal with
    | .failed .. => .error (.terminal source)
    | .eos .. => .ok source

def admitFor (K : Type) [IpcKind K] (limits : Batch.Limits) (input : KBytes) :
    Except (Error K) (Trace K) :=
  admitTrace (readTraceFor K limits input)

def admit (limits : Batch.Limits) (input : KBytes) : Except Error Trace :=
  admitTrace (readTrace limits input)

structure SourceWire {K : Type} [IpcKind K] (limits : Batch.Limits) (input : KBytes) (source : Trace K) : Prop where
  checked : readFor K limits input = .ok source
  wire : TraceWire limits input source
  eos : ∃ offset, source.terminal = .eos source.batches.length offset ∧
    EnvelopeWire limits.schema.ipc input.toList offset .eos ∧ offset + 8 = input.len

structure TerminalWire {K : Type} [IpcKind K] (limits : Batch.Limits) (input : KBytes) (source : Trace K) : Prop where
  trace : readTraceFor K limits input = .ok source
  wire : TraceWire limits input source
  failed : ∃ offset cause remaining,
    source.terminal = .failed source.batches.length offset cause ∧
    remaining + source.batches.length = limits.schema.ipc.batches ∧
    FailureWire limits source.schema input offset remaining cause

end

end Silmaril.Formats.Arrow.RecursiveSchema.Stream.Import
