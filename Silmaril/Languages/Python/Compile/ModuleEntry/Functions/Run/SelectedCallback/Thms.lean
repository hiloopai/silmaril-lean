module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs
import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Thms
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.CallbackPublication

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedCallback

open Core.Closure (Function Heap RuntimeError Value)
open Core.Closure.Executor (CodeTable Event Fault)
open Core.Closure.Finite.Executor (CodeRows)
open Core.Module.Functions (Session)
open SelectedTupleEquality (Active Stop)

theorem refusesSubstitution (lookup : String → Except Stop Value) (table : CodeTable)
    (published changed : Function) (site : Site) (diagnostic : Option String) (value : Core.Closure.ExceptionClass)
    {args : List Value} (expected : lookup site.expected = .ok (.exceptionClass value))
    (callback : lookup site.callback = .ok (.function changed))
    (actuals : site.actuals.mapM (readActual lookup) = .ok args)
    (different : changed ≠ published) :
    select lookup table published site diagnostic = .error .unsupported := by
  simp [select, expected, callback, actuals, different, bind, Except.bind, throw]
  rfl

theorem returned (selected : Selected) (heap : Heap) (value : Value) :
    selected.settle heap (.ok value) =
      .error (.defined (selected.diagnostic.elim .assertionError
        (Core.Closure.assertFailError ∘ Core.Text.ofString))) heap := rfl

theorem raised (selected : Selected) (heap : Heap) (error : RuntimeError) :
    selected.settle heap (.error error) =
      if (Core.Closure.matchingExceptionClass [selected.expected] error.classify).isSome then .ok .none heap
      else .error (.defined error) heap := rfl

theorem finiteStep (rows : CodeRows) (session : Session) (state : Core.Closure.Finite.Executor.State) :
    let concrete := Active.advance rows.project session (.finite rows state)
    let ordinary := Active.advance rows.project session (.ordinary state.project)
    concrete.1 = ordinary.1 ∧ concrete.2.project = ordinary.2.project := by
  have step := Core.Closure.Finite.Executor.runPrefixWith_project rows session.globals session.classBuilder 1 state
  have labels := congrArg Prod.fst step
  have projected := congrArg Prod.snd step
  exact ⟨labels, projected⟩

theorem faultSeparates {scope : Source.Scope} (session : Session) (selected : Selected)
    (heap : Heap) (stack : Core.Closure.Executor.Stack) (fault : Fault) (rest : List (Instruction scope)) :
    settleCallback session selected (.ordinary (.faulted heap stack fault)) rest =
      .finished (session.reached heap)
        (.executorFault fault) := rfl

theorem cutoffSuspends {scope : Source.Scope} (session : Session) (selected : Selected)
    (heap : Heap) (stack : Core.Closure.Executor.Stack) (result : Except RuntimeError Value)
    (rest : List (Instruction scope)) :
    settleCallback session selected (.ordinary (.delivering heap stack result)) rest =
      .selectedCallback session selected (.ordinary (.delivering heap stack result)) rest := rfl

theorem selection_keeps_publication (lookup : String → Except Stop Value) (table : CodeTable)
    (publication : Function) (site : Site) (diagnostic : Option String) (selected : Selected)
    (checked : select lookup table publication site diagnostic = .ok selected) :
    selected.closure = publication ∧ selected.callback = site.callback :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.CallbackPublication.selection_keeps_publication
    lookup table publication site diagnostic selected checked

theorem seeded_keeps_publication (space : Core.Module.SeededCall.Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (witness next : Seeded.AdjacentPublication)
    (outer : String) (selected : Selected) (state : Core.Closure.Executor.State)
    (kept : (Seeded.settleAdjacentCallback space globals witness outer selected state).retained = some next) :
    next = witness ∧ selected.retainsPublication globals state = true :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.CallbackPublication.seeded_keeps_publication
    space globals witness next outer selected state kept

/-- The write log is the unreplayed log at terminal delivery, not the
always-cleared log of the next module session. -/
theorem retainsPublication_iff (selected : Selected) (globals : Core.Closure.Executor.GlobalLookup)
    (heap : Heap) (error : RuntimeError) :
    selected.retainsPublication globals (.finished heap (.error error)) = true ↔
      (Core.Closure.matchingExceptionClass [selected.expected] error.classify).isSome = true ∧
        heap.globalWrites = [] ∧ heap.lookupGlobal globals selected.callback = some (.function selected.closure) := by
  cases found : heap.lookupGlobal globals selected.callback with
  | none => simp [Selected.retainsPublication, found]
  | some value => cases value <;> simp [Selected.retainsPublication, found, and_assoc]

theorem caughtCarries {scope : Source.Scope} (session : Session) (selected : Selected)
    (heap : Heap) (error : RuntimeError) (rest : List (Instruction scope))
    (keep : selected.retainsPublication session.globals (.finished heap (.error error)) = true) :
    settleCallback session selected (.ordinary (.finished heap (.error error))) rest =
      afterDirectPublication (session.reached heap)
        selected.callback selected.closure rest := by
  have h := (retainsPublication_iff selected session.globals heap error).mp keep
  simp only [settleCallback, Active.project, raised, h.1, ite_true, keep]

theorem caughtWithoutWitness {scope : Source.Scope} (session : Session) (selected : Selected)
    (heap : Heap) (error : RuntimeError) (rest : List (Instruction scope))
    (caught : (Core.Closure.matchingExceptionClass [selected.expected] error.classify).isSome = true)
    (drop : selected.retainsPublication session.globals (.finished heap (.error error)) = false) :
    settleCallback session selected (.ordinary (.finished heap (.error error))) rest =
      .ready (session.reached heap) rest := by
  simp only [settleCallback, Active.project, raised, caught, ite_true, drop, Bool.false_eq_true, ite_false]

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedCallback
