module

public import Silmaril.Languages.Python.Symbolic.LivePull.Runtime.Defs
public import Silmaril.Languages.Python.Symbolic.LivePull.Thms
import Silmaril.Proofs.Languages.Python.Symbolic.LivePull.Runtime

public section
namespace Silmaril.Languages.Python.Symbolic.LivePull.Runtime
open Core.Closure Core.Closure.Executor Machine.LivePull

theorem perform_iff (globals : GlobalLookup) (table : CodeTable)
    (heap reached : Heap) (address : Nat) (value : Int) :
    performGenerator Preparation.ordinary globals table heap (.pull address) =
      .ok (.value (.int value)) reached ↔ Performed heap address value reached :=
  Proofs.perform_iff globals table heap reached address value

theorem machine_iff (globals : GlobalLookup) (table : CodeTable)
    (heap reached : Heap) (frame residual : Generator.Frame) (active : Generator.Loop) (value : Int)
    (suspended : frame.loop = some active) (waiting : active.pending = none) :
    Machine.LivePull.Step ⟨heap, frame⟩ (.value (.int value)) ⟨reached, residual⟩ ↔
      performGenerator Preparation.ordinary globals table heap (.pull active.iterator) =
        .ok (.value (.int value)) reached ∧
      (continuation frame active).write active.target (.int value) = .ok residual :=
  Proofs.machine_iff globals table heap reached frame residual active value suspended waiting

theorem frame_failure {H Error : Type}
    (perform : H → Generator.Request → EStateM.Result Error H Generator.Reply)
    {frame : Generator.Frame} {active : Generator.Loop} {heap reached : H}
    {value : Generator.Local} {fault : Generator.Fault}
    (suspended : frame.loop = some active) (waiting : active.pending = none)
    (performed : perform heap (.pull active.iterator) = .ok (.value value) reached)
    (undefined : (continuation frame active).write active.target value = .error fault) (fuel : Nat) :
    Generator.run perform (fuel + 1) frame heap = (.refused fault, reached) :=
  Proofs.frame_failure perform suspended waiting performed undefined fuel

theorem run_success {H Error : Type}
    (perform : H → Generator.Request → EStateM.Result Error H Generator.Reply)
    {frame residual : Generator.Frame} {active : Generator.Loop} {heap reached : H}
    {value : Generator.Local}
    (suspended : frame.loop = some active) (waiting : active.pending = none)
    (performed : perform heap (.pull active.iterator) = .ok (.value value) reached)
    (defined : (continuation frame active).write active.target value = .ok residual) (fuel : Nat) :
    Generator.run perform (fuel + 1) frame heap = Generator.run perform fuel residual reached :=
  Proofs.run_success perform suspended waiting performed defined fuel

end Silmaril.Languages.Python.Symbolic.LivePull.Runtime
