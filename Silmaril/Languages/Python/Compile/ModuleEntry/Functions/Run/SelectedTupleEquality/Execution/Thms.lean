module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Defs
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleDispatch

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality

open Core.Closure (Heap Function)
open Core.Closure.Executor (CodeTable Fault)
open Core.Module.Functions (Session TopFunction reachedSession)

/-- The Finite presentation reads the same allocated interval, including
unbound cells, and preserves the reached write overlay. -/
theorem finiteHeap_project (heap : Heap) (bounded : ∀ address, heap.next ≤ address → heap.contents address = none) :
    (finiteHeap heap).project = heap :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleDispatch.finiteHeap_project heap bounded

/-- Successful real publication and selection use separate steps. The
witness consumed at call entry is exactly the one produced by publication. -/
theorem afterPublication_consumed {scope : Source.Scope} (session reached : Session) (table : CodeTable)
    (name : String) (fn : TopFunction) (instruction : Instruction scope) (tail : List (Instruction scope))
    (candidate : AdjacentTupleSite scope) (selected : Selected)
    (published : session.publish table name fn = .ok reached)
    (adjacent : AdjacentTupleSite.check? name instruction = some candidate)
    (direct : candidate.enterTry = false)
    (checked : select (ordinaryLookup reached) table [fn.closure] candidate.site = .ok selected) :
    runPrefix table 2 (.ready session (.publish name fn :: instruction :: tail)) =
      ([], .selectedTupleCall (.start reached selected none) candidate.target tail) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleDispatch.afterPublication_consumed
    session reached table name fn instruction tail candidate selected published adjacent direct checked

/-- The protected-body entry changes only its control bit. -/
theorem afterPublication_tryEntry {scope : Source.Scope} (session : Session) (table : CodeTable)
    (fn : Function) (candidate : AdjacentTupleSite scope) (tail : List (Instruction scope))
    (enter : candidate.enterTry = true) :
    advance table (.afterPublication session fn candidate tail) =
      ([], .afterPublication session fn {candidate with enterTry := false} tail) := by
  simp [advance, activatePublication, enter]

/-- An intervening instruction outside the checked adjacency clears eligibility. -/
theorem afterPublication_ineligible {scope : Source.Scope} (session : Session) (name : String) (fn : TopFunction)
    (instruction : Instruction scope) (rest : List (Instruction scope))
    (ineligible : AdjacentTupleSite.check? name instruction = none)
    (notCallback : SelectedCallback.Site.check? name instruction = none) :
    afterPublication session name fn (instruction :: rest) = .ready session (instruction :: rest) := by
  simp [afterPublication, ineligible, afterCallbackPublication, notCallback]

/-- Substitution is checked against the recorded descriptor, not the name
or a structurally eligible return body. Refusal takes the original path. -/
theorem stale_direct_fallback {scope : Source.Scope} (table : CodeTable) (session : Session)
    (published substituted : Function) (candidate : AdjacentTupleSite scope) (tail : List (Instruction scope))
    (direct : candidate.enterTry = false) (target : candidate.target = .direct)
    (positional : candidate.site.keywordActuals = none)
    (helper : ordinaryLookup session candidate.site.outer = .ok .assertEqualHelper)
    (inner : ordinaryLookup session candidate.site.inner = .ok (.function substituted))
    (changed : substituted ≠ published) :
    advance table (.afterPublication session published candidate tail) =
      ([], .calling (prepareNestedCall session candidate.destination candidate.site.outer candidate.arguments) tail) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleDispatch.stale_direct_fallback
    table session published substituted candidate tail direct target positional helper inner changed

/-- The actual one-step call loops agree on events, reached executor state,
and the optional observation passed to module settlement. -/
theorem selected_step_project (rows : Core.Closure.Finite.Executor.CodeRows) (session : Session) (selected : Selected)
    (state : Core.Closure.Finite.Executor.State) :
    let concrete := Progress.advance rows.project ⟨session, selected, .finite rows state⟩
    let ordinary := Progress.advance rows.project ⟨session, selected, .ordinary state.project⟩
    concrete.1 = ordinary.1 ∧ concrete.2.active.project = ordinary.2.active.project ∧
      concrete.2.observation? = ordinary.2.observation? :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleDispatch.selected_step_project rows session selected state

/-- The next direct site inherits the actual selected descriptor and reached
state only after both return and successful comparison with no overlay writes. -/
theorem settleSelected_carries {scope : Source.Scope} (call : Progress) (observed : Observation)
    (tail rest : List (Instruction scope)) (next : AdjacentTupleSite scope)
    (terminal : call.observation? = some observed) (completion : observed.completion = .ok ())
    (retained : observed.retainsPublication = true)
    (adjacent : AdjacentTupleSite.nextDirect? call.selected.site.inner tail = some (next, rest)) :
    settleSelected call .direct tail = .afterPublication
      (call.session.reached observed.heap)
      call.selected.closure next rest := by
  simp [settleSelected, terminal, projectCompletion, completion, afterSettledTuple, retained, afterDirectPublication, adjacent]

theorem afterSettledTuple_dropsWrites {scope : Source.Scope} (reached : Session) (selected : Selected)
    (observed : Observation) (rest : List (Instruction scope)) (writes : observed.heap.globalWrites.isEmpty = false) :
    afterSettledTuple reached selected observed rest = .ready reached rest := by
  cases completion : observed.completion <;> cases helper : observed.helper <;>
    simp [afterSettledTuple, Observation.retainsPublication, completion, helper, writes]

/-- Without a terminal observation there is no handler delivery, completion,
or extra step beyond module fuel. -/
theorem settleSelected_pending {scope : Source.Scope} (call : Progress) (target : SelectedTarget scope)
    (tail : List (Instruction scope)) (paused : call.observation? = none) :
    settleSelected call target tail = .selectedTupleCall call target tail := by simp [settleSelected, paused]

/-- A reached failure uses the same handler transitions as an existing
`try` call; no pair is constructed by statement completion. -/
theorem settleSelected_raised {scope : Source.Scope} (call : Progress) (steps : List (TryStep scope))
    (phase : TryPhase scope) (tail : List (Instruction scope)) (observed : Observation) (error : Core.Closure.RuntimeError)
    (terminal : call.observation? = some observed) (completion : observed.completion = .error (.raised error)) :
    settleSelected call (.protectedBody steps phase) tail =
      resumeTry (finishTrySuite
        (call.session.reached observed.heap) (.raised error) phase) tail := by
  simp [settleSelected, terminal, projectCompletion, completion]

theorem settleSelected_fault {scope : Source.Scope} (call : Progress) (steps : List (TryStep scope))
    (phase : TryPhase scope) (tail : List (Instruction scope)) (observed : Observation) (fault : Fault)
    (terminal : call.observation? = some observed) (completion : observed.completion = .error (.executorFault fault)) :
    settleSelected call (.protectedBody steps phase) tail =
      resumeTry (finishTrySuite
        (call.session.reached observed.heap) (.executorFault fault) phase) tail := by
  simp [settleSelected, terminal, projectCompletion, completion]

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality
