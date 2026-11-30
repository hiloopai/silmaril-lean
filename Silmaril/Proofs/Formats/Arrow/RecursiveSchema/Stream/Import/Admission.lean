module

public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Import.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Thms

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Import

open Silmaril.Formats.Arrow.RecursiveSchema
open Silmaril.Formats.Arrow.RecursiveSchema.Stream
open Silmaril.Formats.Arrow.RecursiveSchema.Stream.Import

public theorem admit_iff {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes}
    {source : Trace K} :
    admitFor K limits input = .ok source ↔ readFor K limits input = .ok source := by
  constructor
  · intro accepted
    cases decoded : readTraceFor K limits input with
    | error => simp [admitFor, admitTrace, decoded] at accepted
    | ok trace =>
      cases terminal : trace.terminal with
      | failed => simp [admitFor, admitTrace, decoded, terminal] at accepted
      | eos ordinal offset =>
        have same : trace = source := by simpa [admitFor, admitTrace, decoded, terminal] using accepted
        subst source
        exact Stream.readFor_iff.mpr ⟨decoded, ordinal, offset, terminal⟩
  · intro strict
    obtain ⟨decoded, _, _, terminal⟩ := Stream.readFor_iff.mp strict
    simp [admitFor, admitTrace, decoded, terminal]

public theorem admit_wire {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes}
    {source : Trace K}
    (accepted : admitFor K limits input = .ok source) : SourceWire limits input source := by
  have strict := admit_iff.mp accepted
  obtain ⟨decoded, ordinal, offset, terminal⟩ := Stream.readFor_iff.mp strict
  obtain ⟨count, envelope, extent⟩ := Stream.readTraceFor_eos decoded terminal
  subst ordinal
  exact ⟨strict, Stream.readTraceFor_wire decoded, offset, terminal, envelope, extent⟩

public theorem admit_terminal_wire {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes}
    {source : Trace K}
    (rejected : admitFor K limits input = .error (.terminal source)) : TerminalWire limits input source := by
  cases decoded : readTraceFor K limits input with
  | error => simp [admitFor, admitTrace, decoded] at rejected
  | ok trace =>
    cases terminal : trace.terminal with
    | eos => simp [admitFor, admitTrace, decoded, terminal] at rejected
    | failed ordinal offset cause =>
      simp only [admitFor, admitTrace, decoded, terminal, Except.error.injEq, Error.terminal.injEq] at rejected
      subst source
      obtain ⟨count, remaining, budget, failure⟩ := Stream.readTraceFor_failure decoded terminal
      subst ordinal
      exact ⟨decoded, Stream.readTraceFor_wire decoded, offset, cause, remaining, terminal, budget, failure⟩

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Import
