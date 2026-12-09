module

public import Silmaril.Languages.Python.Compile.Closure.Run.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.Thms
import Silmaril.Proofs.Languages.Python.Compile.Closure.Run.Correspondence

public section
namespace Silmaril.Languages.Python.Compile.Closure.Run

open Core.Closure (CodeRef Layout Value)
open Core.Closure.Dispatch (Definition resolve)
open Core.Closure.Executor (Event State labelled runPrefix)

theorem lower_complete {layout : Layout} {source : Link.Code layout}
    {target : Core.Closure.Executor.Body layout} (translated : Translation source target) :
    lowerCode source = some ⟨target, translated⟩ :=
  Proofs.Languages.Python.Compile.Closure.Run.lower_complete translated

theorem lower_rejected_iff {layout : Layout} (source : Link.Code layout) :
    lowerCode source = none ↔ ¬∃ target, Translation source target :=
  Proofs.Languages.Python.Compile.Closure.Run.lower_rejected_iff source

theorem Compiled.resolve_entry {source : Source.Module} (compiled : Compiled source) :
    ∃ target : Core.Closure.Executor.Body compiled.entry.layout,
      Translation (Link.linkBody 1 compiled.sourceBody.moduleTree compiled.sourceBody.code).code target ∧
      resolve compiled.table compiled.entry = .ok
        { parameters := compiled.sourceBody.parameters
          body := target
          freevars := (Link.link compiled.sourceBody).entryFreeVars
          cellvars := (Link.link compiled.sourceBody).entryCellVars
          codeNames := (Link.link compiled.sourceBody).entryCodeNames } :=
  Proofs.Languages.Python.Compile.Closure.Run.resolve_entry compiled

theorem Compiled.resolve_reference {source : Source.Module} (compiled : Compiled source)
    {path : Source.BlockPath} {ref : CodeRef}
    (emitted : (path, ref) ∈ (Link.link compiled.sourceBody).references) :
    ∃ (definition : Definition Link.Code ref.layout) (target : Core.Closure.Executor.Body ref.layout),
      resolve (Link.link compiled.sourceBody).table ref = .ok definition ∧
      Translation definition.body target ∧
      resolve compiled.table ref = .ok
        { parameters := definition.parameters
          body := target
          freevars := definition.freevars
          cellvars := definition.cellvars
          codeNames := definition.codeNames
          varnames := definition.varnames
          fixedNames := definition.fixedNames
          collectPositionals := definition.collectPositionals
          savedPositionals := definition.savedPositionals,
          exactNullary := definition.exactNullary
          keywordCollector := definition.keywordCollector } :=
  Proofs.Languages.Python.Compile.Closure.Run.resolve_reference compiled emitted

theorem run_path {source : Source.Module} {compiled : Compiled source} {arguments : List Value}
    {fuel : Nat} {initial residual : State} {events : List Event}
    (started : start compiled arguments = .ok initial)
    (observed : run compiled arguments fuel = .ok (events, residual)) :
    (labelled compiled.table).Path initial events residual := by
  have exactRun : runPrefix compiled.table fuel initial = (events, residual) := by
    simpa [run, started] using observed
  simpa only [exactRun] using Core.Closure.Executor.run_path compiled.table fuel initial

/-- Returning a newly created closure delivers the function with the reached
heap, including a tuple when the closure has a single capture. -/
theorem returnClosure_delivers {layout : Layout} (table : Core.Closure.Executor.CodeTable)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap)
    (frame : Core.Closure.Frame layout) (ref : CodeRef)
    (captures : Fin ref.layout.captures → Core.Closure.CaptureSlot layout)
    (stack : Core.Closure.Executor.Stack) {reached : Core.Closure.Heap} {value : Value}
    (created : Core.Closure.Executor.createClosureWith .ordinary heap (frame.closure ref captures) =
      .ok value reached) :
    Core.Closure.Executor.StepIn table globals (.running heap frame (.ret (.closure ref captures)) stack)
      none (.delivering reached stack (.ok value)) :=
  .ret (created ▸ .closure heap ref captures)

/-- The lexical descriptor uses the current frame, then operands are read
in order. Dispatch enters the child with an ordinary return continuation. -/
theorem returnClosureCall_enters {table : Core.Closure.Executor.CodeTable}
    {globals : Core.Closure.Executor.GlobalLookup} {heap reached : Core.Closure.Heap}
    {layout : Layout} {frame : Core.Closure.Frame layout} {ref : CodeRef}
    {captures : Fin ref.layout.captures → Core.Closure.CaptureSlot layout}
    {stack : Core.Closure.Executor.Stack} {operands : List (Core.Closure.Executor.Operand layout)}
    {values : List Value} {active : Core.Closure.Dispatch.Active Core.Closure.Executor.Body
      Core.Closure.Executor.Continuation}
    {afterCreation : Core.Closure.Heap} {value : Value}
    (created : Core.Closure.Executor.createClosureWith .ordinary heap (frame.closure ref captures) =
      .ok value afterCreation)
    (arguments : Core.Closure.Executor.ArgumentsIn globals frame afterCreation operands (.ok values reached))
    (entered : Core.Closure.Dispatch.Dispatches table values reached ⟨layout, frame, none⟩ stack
      value active) :
    Core.Closure.Executor.StepIn table globals
      (.running heap frame (.returnCall (.closure ref captures) operands) stack)
      (some (.enter value)) (Core.Closure.Executor.enter active) :=
  .call (.ok (created ▸ .closure heap ref captures) arguments) entered

theorem returnClosureCall_argumentError {table : Core.Closure.Executor.CodeTable}
    {globals : Core.Closure.Executor.GlobalLookup} {heap reached : Core.Closure.Heap}
    {layout : Layout} {frame : Core.Closure.Frame layout} {ref : CodeRef}
    {captures : Fin ref.layout.captures → Core.Closure.CaptureSlot layout}
    {stack : Core.Closure.Executor.Stack} {operands : List (Core.Closure.Executor.Operand layout)}
    {error : Core.Closure.RuntimeError} {afterCreation : Core.Closure.Heap} {value : Value}
    (created : Core.Closure.Executor.createClosureWith .ordinary heap (frame.closure ref captures) =
      .ok value afterCreation)
    (failed : Core.Closure.Executor.ArgumentsIn globals frame afterCreation operands (.error (.defined error) reached)) :
    Core.Closure.Executor.StepIn table globals
      (.running heap frame (.returnCall (.closure ref captures) operands) stack)
      none (.delivering reached stack (.error error)) :=
  .callError (.argumentError (by rw [← created]; exact .closure heap ref captures) failed)

theorem returnClosureCall_forwards (table : Core.Closure.Executor.CodeTable)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap)
    {layout : Layout} (frame : Core.Closure.Frame layout) (stack : Core.Closure.Executor.Stack)
    (result : Core.Closure.Result) :
    Core.Closure.Executor.StepIn table globals (.receiving heap ⟨layout, frame, none⟩ stack result)
      none (.delivering heap stack result) := by
  cases result with
  | ok value => exact .receiveReturn rfl
  | error error => exact .receiveError heap _ stack error

/-- After successful call delivery, the returned value occupies the
private local and the remaining body returns that value. -/
theorem returnedLocalCall_resume {layout : Layout} (heap : Core.Closure.Heap)
    (frame : Core.Closure.Frame layout) (slot : Fin layout.locals) (value : Value)
    (stack : Core.Closure.Executor.Stack) :
    Core.Closure.Executor.resumeStore heap frame (.local slot) value (.ret (.read (.local slot))) stack =
      (none, .running heap
        { frame with locals := fun query => if query = slot then some value else frame.locals query }
        (.ret (.read (.local slot))) stack) := rfl

end Silmaril.Languages.Python.Compile.Closure.Run
