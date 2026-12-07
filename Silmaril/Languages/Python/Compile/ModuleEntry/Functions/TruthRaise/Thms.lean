module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TruthRaise.Defs

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TruthRaise

open Core.Closure (Heap Value Failure)

theorem run_truthy {scope : Source.Scope} (heap : Heap) (read : String → Except Failure Value) (plan : Plan scope)
    (value : Value) (found : read plan.subject = .ok value) (trueValue : truth? heap value = some true) :
    run heap read plan = .ok () := by
  simp only [run, found, bind, Except.bind, trueValue]
  rfl

theorem run_readFailure {scope : Source.Scope} (heap : Heap) (read : String → Except Failure Value) (plan : Plan scope)
    (failure : Failure) (failed : read plan.subject = .error failure) :
    run heap read plan = .error failure := by
  rw [run, failed]
  rfl

theorem raiseArm_calleeFailure {scope : Source.Scope} (read : String → Except Failure Value)
    (arm : ExceptionalTry.RaiseCall scope) (failure : Failure) (failed : read arm.name = .error failure) :
    raiseArm read arm = .error failure := by
  rw [raiseArm, failed]
  rfl

theorem raiseArm_argumentFailure {scope : Source.Scope} (read : String → Except Failure Value)
    (arm : ExceptionalTry.RaiseCall scope) (callee : Value) {name : Source.Name}
    {reference : GlobalReference scope name} (failure : Failure)
    (found : read arm.name = .ok callee) (argument : arm.argument = some (.read name reference))
    (failed : read name = .error failure) : raiseArm read arm = .error failure := by
  simp only [raiseArm, found, argument, failed, bind, Except.bind]

theorem run_unsupportedTruth {scope : Source.Scope} (heap : Heap) (read : String → Except Failure Value)
    (plan : Plan scope) (value : Value) (found : read plan.subject = .ok value)
    (unsupported : truth? heap value = none) : run heap read plan = .error .unsupportedPreparedCall := by
  simp only [run, found, bind, Except.bind, unsupported]
  rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TruthRaise
