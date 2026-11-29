module

public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Import.Defs
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Import.Admission

namespace Silmaril.Formats.Arrow.RecursiveSchema.Stream.Import

public section

theorem admitFor_iff {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes} {source : Trace K} :
    admitFor K limits input = .ok source ↔ readFor K limits input = .ok source :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Import.admit_iff

theorem admitFor_wire {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes} {source : Trace K}
    (accepted : admitFor K limits input = .ok source) : SourceWire limits input source :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Import.admit_wire accepted

theorem admitFor_terminal_wire {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes} {source : Trace K}
    (rejected : admitFor K limits input = .error (.terminal source)) : TerminalWire limits input source :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Import.admit_terminal_wire rejected

theorem admit_iff {limits : Batch.Limits} {input : KBytes} {source : Trace} :
    admit limits input = .ok source ↔ read limits input = .ok source :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Import.admit_iff

theorem admit_wire {limits : Batch.Limits} {input : KBytes} {source : Trace}
    (accepted : admit limits input = .ok source) : SourceWire limits input source :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Import.admit_wire accepted

theorem admit_terminal_wire {limits : Batch.Limits} {input : KBytes} {source : Trace}
    (rejected : admit limits input = .error (.terminal source)) : TerminalWire limits input source :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Import.admit_terminal_wire rejected

end

end Silmaril.Formats.Arrow.RecursiveSchema.Stream.Import
