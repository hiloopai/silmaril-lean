module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs
import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Thms

public section
namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SeededAdjacentTuple

open Silmaril.Languages.Python
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality (seededLookup select)
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ExceptionalTry (Plan Outcome)
open Silmaril.Languages.Python.Core.Closure (Function Heap)
open Silmaril.Languages.Python.Core.Module.SeededCall (Namespace)

theorem selectAdjacentTuple_substituted (space : Namespace) (context : CallContext) (publication : AdjacentPublication)
    (site : SelectedTupleEquality.Site) (live : Function)
    (helper : seededLookup (applyGlobalWrites space context.heap) site.outer = .ok .assertEqualHelper)
    (inner : seededLookup (applyGlobalWrites space context.heap) site.inner = .ok (.function live))
    (changed : live ≠ publication.closure) :
    selectAdjacentTuple? space context publication site = none := by
  have rejected := SelectedTupleEquality.select_unrecorded (seededLookup (applyGlobalWrites space context.heap))
    context.table [publication.closure] site live helper inner (by simpa using changed)
  simp [selectAdjacentTuple?, rejected, Except.toOption]

theorem runAdjacentTuple {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (publication : AdjacentPublication) (destination : Core.Module.Functions.Destination) (name : String)
    (arguments : List Argument) (tail : List (Instruction scope)) (lists : Core.Module.ListHeap)
    (item : Effect) (heap : Heap) (retained : Option AdjacentPublication)
    (observed : observeAdjacentTupleResult? (scope := scope) space context publication (.nestedCall destination name arguments) =
      some ⟨(item, heap), retained⟩) :
    runInstructionsIn space context (.nestedCall destination name arguments :: tail) lists (some publication) =
      let reached := item.reachedNamespace space
      match item.binding with
      | .error failure => ⟨reached, .error failure, item.calls, heap, lists⟩
      | .ok binding =>
        let rest := runInstructionsIn (applyBinding reached binding) {context with heap} tail lists
          (carriedAdjacent? (some ⟨(item, heap), retained⟩) tail)
        {rest with calls := item.calls ++ rest.calls} := by
  cases binding : item.binding <;> simp [runInstructionsIn, observed, binding]

theorem runTryCallsAdjacent_nonPython {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (publication : AdjacentPublication) (plan : Plan (TryStep scope)) (item : Effect) (heap : Heap)
    (failed : ModuleFailure)
    (observed : observeAdjacentTuple? space context publication (.tryCalls plan) = some (item, heap))
    (binding : item.binding = .error failed) (notPython : failed.isPythonError = false) :
    runTryCallsAdjacent space context plan (some publication) =
      settleTryCall ⟨space.moduleGlobals, context.heap, context.escaped, []⟩ space false item heap := by
  simp [runTryCallsAdjacent, observed, settleTryCall, finishGlobalWrites, binding, finishTryPlan,
    Compile.ModuleEntry.Functions.ExceptionalTry.afterBodyWith, Compile.ModuleEntry.Functions.ExceptionalTry.runCleanup,
    Outcome.canEnterCleanup, notPython]

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SeededAdjacentTuple
