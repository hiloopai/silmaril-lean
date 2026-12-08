module

public import Silmaril.Languages.Python.Symbolic.Exhaustion.Runtime.Defs
public import Silmaril.Languages.Python.Symbolic.Exhaustion.Thms
import Silmaril.Proofs.Languages.Python.Symbolic.Exhaustion.Runtime

public section
namespace Silmaril.Languages.Python.Symbolic.Exhaustion.Runtime
open Core.Closure Core.Closure.Executor Machine.Exhaustion

theorem perform_iff {H : Type} (ops : Preparation H) (globals : GlobalLookup) (table : CodeTable)
    (heap : H) (address : Nat) :
    Executor.performGenerator ops globals table heap (.pull address) = .ok .exhausted heap ↔
      ExhaustedRequest ops heap address := Proofs.perform_iff ops globals table heap address

theorem machine_iff {H : Type} (ops : Preparation H) (globals : GlobalLookup) (table : CodeTable)
    (heap : H) (frame : Generator.Frame) (active : Generator.Loop)
    (suspended : frame.loop = some active) (waiting : active.pending = none) :
    Machine.Exhaustion.Step ⟨ops.project heap, frame⟩ .exhausted ⟨ops.project heap, resume frame⟩ ↔
      Executor.performGenerator ops globals table heap (.pull active.iterator) = .ok .exhausted heap :=
  Proofs.machine_iff ops globals table heap frame active suspended waiting

theorem external_failure {H Error : Type}
    (perform : H → Generator.Request → EStateM.Result Error H Generator.Reply)
    {frame : Generator.Frame} {active : Generator.Loop} {heap reached : H} {error : Error}
    (suspended : frame.loop = some active) (waiting : active.pending = none)
    (failed : perform heap (.pull active.iterator) = .error error reached) (fuel : Nat) :
    Generator.run perform (fuel + 1) frame heap = (.failed error, reached) :=
  Proofs.external_failure perform suspended waiting failed fuel

end Silmaril.Languages.Python.Symbolic.Exhaustion.Runtime
