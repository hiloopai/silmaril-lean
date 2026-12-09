module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SeededAdjacentTuple

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded

open Core.Closure (Function Heap)
open Core.Module.SeededCall (Namespace)
open SelectedTupleEquality (Site Selected seededLookup select runSelected settleSeeded)

/-- No frame-builtins adapter or old ledger entry can replace the selected
adjacent function. Selection uses the reached overlay over the namespace. -/
theorem selectAdjacentTuple_substituted (space : Namespace) (context : CallContext) (publication : AdjacentPublication)
    (site : Site) (live : Function)
    (helper : seededLookup (applyGlobalWrites space context.heap) site.outer = .ok .assertEqualHelper)
    (inner : seededLookup (applyGlobalWrites space context.heap) site.inner = .ok (.function live))
    (changed : live ≠ publication.closure) :
    selectAdjacentTuple? space context publication site = none :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SeededAdjacentTuple.selectAdjacentTuple_substituted
    space context publication site live helper inner changed

theorem selectAdjacentTuple_frame (space : Namespace) (context : CallContext) (publication : AdjacentPublication)
    (site : Site) (frame : context.frameBuiltins.isSome = true) :
    selectAdjacentTuple? space context publication site = none := by simp [selectAdjacentTuple?, frame]

/-- The scoped route uses the same executor and the same Seeded terminal
observation adapter as the standalone continuation. -/
theorem observeAdjacentTuple_checked {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (publication : AdjacentPublication) (instruction : Instruction scope) (candidate : AdjacentTupleSite scope)
    (selected : Selected)
    (adjacent : AdjacentTupleSite.check? publication.name instruction = some candidate)
    (prepared : selectAdjacentTuple? space context publication candidate.site = some selected) :
    observeAdjacentTuple? space context publication instruction = some
      (settleSeeded space candidate.site (runSelected (callbackSession space context.heap) context.table context.fuel selected)) := by
  simp [observeAdjacentTuple?, observeAdjacentTupleResult?, adjacent, prepared, bind, Option.bind, pure]

/-- A successful direct comparison passes the original witness and the
original settlement. There is no new binding or replay of publication. -/
theorem observeAdjacentTuple_carries {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (publication : AdjacentPublication) (instruction : Instruction scope) (candidate : AdjacentTupleSite scope)
    (selected : Selected)
    (adjacent : AdjacentTupleSite.check? publication.name instruction = some candidate)
    (prepared : selectAdjacentTuple? space context publication candidate.site = some selected)
    (direct : candidate.target = .direct)
    (success : (runSelected (callbackSession space context.heap) context.table context.fuel selected).retainsPublication = true) :
    observeAdjacentTupleResult? space context publication instruction = some
      ⟨settleSeeded space candidate.site (runSelected (callbackSession space context.heap) context.table context.fuel selected),
        some publication⟩ := by
  simp [observeAdjacentTupleResult?, adjacent, prepared, direct, success, bind, Option.bind, pure]

/-- Refusal does not change the original operands, namespace or adapter. -/
theorem runAdjacentTuple_fallback {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (publication : AdjacentPublication) (destination : Core.Module.Functions.Destination) (name : String)
    (arguments : List Argument) (tail : List (Instruction scope)) (lists : Core.Module.ListHeap)
    (refused : observeAdjacentTuple? (scope := scope) space context publication (.nestedCall destination name arguments) = none)
    (captured : observeCapturedPositionalTuple? (scope := scope) space context publication
      (.nestedCall destination name arguments) = none) :
    runInstructionsIn space context (.nestedCall destination name arguments :: tail) lists (some publication) =
      runInstructionsIn space context (.nestedCall destination name arguments :: tail) lists := by
  have absent : observeAdjacentTupleResult? (scope := scope) space context publication (.nestedCall destination name arguments) = none := by
    simpa [observeAdjacentTuple?] using refused
  simp [runInstructionsIn, absent, captured, observeCapturedKeyword?, observeAdjacentCallbackResult?,
    SelectedCallback.Site.check?, bind, Option.bind]

/-- A captured miss never consults the ambient Seeded builtin table. -/
theorem capturedKeywordLookup_missing (space : Namespace) (heap : Heap)
    (entries : List Core.Module.Dictionary.NamespaceEntry) (name : String)
    (global : Core.Module.SeededCall.lookupBinding (applyGlobalWrites space heap).moduleGlobals name = none)
    (captured : Core.Module.Dictionary.namespaceLookup entries (Core.Closure.Class.attributeKey name) = none) :
    capturedKeywordLookup space heap entries name = .error (.raised (.nameError name)) := by
  simp [capturedKeywordLookup, collectorFrameRead, global, captured]

/-- The reached module binding wins even when it cannot be projected. -/
theorem capturedKeywordLookup_global (space : Namespace) (heap : Heap)
    (entries : List Core.Module.Dictionary.NamespaceEntry) (name : String) (value : Core.Module.SeededCall.Value)
    (global : Core.Module.SeededCall.lookupBinding (applyGlobalWrites space heap).moduleGlobals name = some value) :
    capturedKeywordLookup space heap entries name =
      (ordinaryValue? value).elim (.error .unsupported) .ok := by
  cases projected : ordinaryValue? value <;> simp [capturedKeywordLookup, collectorFrameRead, global, projected]

/-- Only the keyword action can take the new captured-frame path. -/
theorem observeCapturedKeyword_positional {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (publication : AdjacentPublication) (destination : Core.Module.Functions.Destination)
    (name : String) (arguments : List Argument) :
    observeCapturedKeyword? (scope := scope) space context publication (.nestedCall destination name arguments) = none := rfl

/-- A lookup stop has no synthetic call receipt. The reached write overlay
is replayed before reporting the stop, just as on a selected invocation. -/
theorem capturedKeywordRefusal_noReceipt (space : Namespace) (context : CallContext)
    (stop : SelectedTupleEquality.Stop) : (capturedKeywordRefusal space context stop).1.calls = [] := rfl

/-- No tuple operand is prepared if the captured outer read fails. -/
theorem observeCapturedTupleResult_lookupError {space : Namespace} {context : CallContext}
    {publication : AdjacentPublication} {site : Site} {entries : List Core.Module.Dictionary.NamespaceEntry}
    {stop : SelectedTupleEquality.Stop}
    (h : capturedKeywordLookup space context.heap entries site.outer = .error stop) :
    observeCapturedTupleResult space context publication site entries =
      ⟨capturedKeywordRefusal space context stop, none⟩ := by
  simp [observeCapturedTupleResult, select, h, bind, Except.bind]

/-- An intervening scalar step cannot carry adjacency into its tail. -/
theorem runScalar_dropsAdjacency {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (publication : AdjacentPublication) (action : ModuleEntry.Action scope) (tail : List (Instruction scope))
    (lists : Core.Module.ListHeap) :
    runInstructionsIn space context (.scalar action :: tail) lists (some publication) =
      runInstructionsIn space context (.scalar action :: tail) lists := rfl

/-- Deliver the selected statement's reached heap and each genuine receipt
once, before considering the next instruction. -/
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
        {rest with calls := item.calls ++ rest.calls} :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SeededAdjacentTuple.runAdjacentTuple
    space context publication destination name arguments tail lists item heap retained observed

/-- Skip the original first statement exactly once when it already ran via
selection. The original handler operations receive its reached outcome. -/
theorem runTryCallsAdjacent_checked {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (publication : AdjacentPublication) (plan : ExceptionalTry.Plan (TryStep scope)) (item : Effect) (heap : Heap)
    (observed : observeAdjacentTuple? space context publication (.tryCalls plan) = some (item, heap)) :
    runTryCallsAdjacent space context plan (some publication) =
      let live := liveNamePlan plan
      let step := tryPlanStepIn space context live
      let first := settleTryCall ⟨space.moduleGlobals, context.heap, context.escaped, []⟩ space false item heap
      let body := match first.completion with
        | .error _ => first
        | .ok () => ExceptionalTry.runReachedSuite (step true none) first.reached plan.body.tail
      finishTryPlan space step none body plan (if live then context.frameBuiltins else none) := by
  simp only [runTryCallsAdjacent, observed]
  cases (settleTryCall ⟨space.moduleGlobals, context.heap, context.escaped, []⟩ space false item heap).completion <;> simp

/-- An executor fault or cutoff preserves the reached state and never enters
an arm or `finally`; receipt creation remains the settlement adapter's job. -/
theorem runTryCallsAdjacent_nonPython {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (publication : AdjacentPublication) (plan : ExceptionalTry.Plan (TryStep scope)) (item : Effect) (heap : Heap)
    (failed : ModuleFailure)
    (observed : observeAdjacentTuple? space context publication (.tryCalls plan) = some (item, heap))
    (binding : item.binding = .error failed) (notPython : failed.isPythonError = false) :
    runTryCallsAdjacent space context plan (some publication) =
      settleTryCall ⟨space.moduleGlobals, context.heap, context.escaped, []⟩ space false item heap :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SeededAdjacentTuple.runTryCallsAdjacent_nonPython
    space context publication plan item heap failed observed binding notPython

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded
