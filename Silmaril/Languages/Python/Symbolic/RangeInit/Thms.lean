module

public import Silmaril.Languages.Python.Symbolic.RangeInit.Defs
import Silmaril.Proofs.Languages.Python.Symbolic.RangeInit

public section
namespace Silmaril.Languages.Python.Symbolic.RangeInit
open Core.Closure Core.Closure.Executor Machine.RangeInit Semantics.SOS

theorem step_iff_derivation (globals : GlobalLookup) (before after : Memory) (reply : Generator.Reply) :
    Machine.RangeInit.Step globals before reply after ↔ Derives (rules globals) (.step before reply after) :=
  Proofs.step_iff_derivation globals before after reply

theorem perform_iff (globals : GlobalLookup) (table : CodeTable) (heap reached : Heap)
    (frame : Generator.Frame) (args : List Generator.Read) (identity : Nat) :
    performGenerator Preparation.ordinary globals table heap (.acquireRange args frame) =
      .ok (.cursor identity) reached ↔
    ∃ range, prepareGeneratorRange globals heap frame args = .ok range ∧
      identity = address heap range ∧ reached = allocated heap range :=
  Proofs.perform_iff globals table heap reached frame args identity

theorem machine_iff (globals : GlobalLookup) (table : CodeTable) (heap reached : Heap)
    (frame : Generator.Frame) (target identity : Nat) (args : List Generator.Read)
    (body : List Generator.Step) (rest : List Generator.Clause)
    (idle : frame.loop = none) (pending : frame.pending = .eachRange target args body :: rest) :
    Machine.RangeInit.Step globals ⟨heap, frame⟩ (.cursor identity)
      ⟨reached, resume frame target identity body rest⟩ ↔
    performGenerator Preparation.ordinary globals table heap (.acquireRange args frame) =
      .ok (.cursor identity) reached :=
  Proofs.machine_iff globals table heap reached frame target identity args body rest idle pending

theorem run_initialized (globals : GlobalLookup) (table : CodeTable) (heap : Heap)
    (frame : Generator.Frame) (target : Nat) (args : List Generator.Read)
    (body : List Generator.Step) (rest : List Generator.Clause) (range : RangeArguments)
    (idle : frame.loop = none) (pending : frame.pending = .eachRange target args body :: rest)
    (prepared : prepareGeneratorRange globals heap frame args = .ok range) (fuel : Nat) :
    Generator.run (performGenerator Preparation.ordinary globals table) (fuel + 1) frame heap =
      Generator.run (performGenerator Preparation.ordinary globals table) fuel
        (resume frame target (address heap range) body rest) (allocated heap range) :=
  Proofs.run_initialized globals table heap frame target args body rest range idle pending prepared fuel

theorem preparation_failure (globals : GlobalLookup) (table : CodeTable) (heap : Heap)
    (frame : Generator.Frame) (target : Nat) (args : List Generator.Read)
    (body : List Generator.Step) (rest : List Generator.Clause) (failure : Failure)
    (idle : frame.loop = none) (pending : frame.pending = .eachRange target args body :: rest)
    (failed : prepareGeneratorRange globals heap frame args = .error failure) (fuel : Nat) :
    Generator.run (performGenerator Preparation.ordinary globals table) (fuel + 1) frame heap =
      (.failed failure, heap) :=
  Proofs.preparation_failure globals table heap frame target args body rest failure idle pending failed fuel

end Silmaril.Languages.Python.Symbolic.RangeInit
