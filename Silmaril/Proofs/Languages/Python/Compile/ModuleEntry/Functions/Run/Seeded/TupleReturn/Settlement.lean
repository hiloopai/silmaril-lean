module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs

public section
namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.TupleReturn

open Silmaril.Languages.Python
open Compile.ModuleEntry.Functions.Run (Instruction)
open Compile.ModuleEntry.Functions.Run.Seeded
open Core.Module.SeededCall (Namespace Value)

theorem run_result {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name target : String} {closure : Core.Closure.Function}
    {arguments operands : List Core.Module.Functions.Operand}
    {values : List Value} {rest : List (Instruction scope)} {lists : Core.Module.ListHeap}
    (resolved : Core.Module.SeededCall.resolveCall space #v[] (.global name)
      (arguments.map lowerCallOperand) = .ok (.function closure, values))
    (profile : factoryOperands values = some operands)
    (notFactory : context.acceptsFactory closure operands.length = false)
    (admitted : context.acceptsTupleResult closure operands.length = true)
    (nonTuple : capturedTupleFlat context name = false) :
    runInstructionsIn space context (.call (.bindGlobal target) name arguments :: rest) lists =
      match ordinaryCall space context closure operands with
      | .finished heap (.ok (.tuple items)) =>
        let tail := runInstructionsIn ((applyGlobalWrites space heap).bindGlobal target (.returnedTuple items))
          { context with heap := heap.clearGlobalWrites } rest lists
        { tail with calls := ⟨name, ⟨.ok (.returnedTuple items), none⟩⟩ :: tail.calls }
      | .finished heap (.ok (.functionTuple first others)) =>
        let value := Core.Module.SeededCall.Value.functionTuple first others
        let tail := runInstructionsIn ((applyGlobalWrites space heap).bindGlobal target value)
          { context with heap := heap.clearGlobalWrites, escaped := first :: (others ++ context.escaped) } rest lists
        { tail with calls := ⟨name, ⟨.ok value, none⟩⟩ :: tail.calls }
      | .finished heap (.ok _) =>
        ⟨applyGlobalWrites space heap, .error .unsupported, [⟨name, ⟨.error .unsupported, none⟩⟩], heap.clearGlobalWrites, lists⟩
      | .finished heap (.error error) =>
        let failure := callbackError (applyGlobalWrites space heap) error
        ⟨applyGlobalWrites space heap, .error (.ofCall failure), [⟨name, ⟨.error failure, none⟩⟩], heap.clearGlobalWrites, lists⟩
      | .faulted heap _ fault => ⟨applyGlobalWrites space heap, .error (.directCallFault fault), [], heap.clearGlobalWrites, lists⟩
      | .running heap .. | .delivering heap .. | .receiving heap .. =>
        ⟨applyGlobalWrites space heap, .error .directCallFuelExhausted, [], heap.clearGlobalWrites, lists⟩ := by
  simp only [runInstructionsIn, effectWithLists, effect, observeModuleFlatCallIn, nonTuple, capturedFlatOperands?,
    observeFlatCallIn, resolved, invokeFlatCall, profile, notFactory,
    admitted, Bool.false_eq_true, ite_false, ite_true]
  generalize ordinaryCall space context closure operands = state
  cases state with
  | finished heap result =>
    cases result with
    | ok value => cases value <;> rfl
    | error error => rfl
  | _ => rfl

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.TupleReturn
