module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Defs
import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Thms
import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Thms

public section
namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleDispatch

open Silmaril.Languages.Python
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality
open Silmaril.Languages.Python.Core.Closure (Heap Function)
open Silmaril.Languages.Python.Core.Closure.Executor (CodeTable)
open Silmaril.Languages.Python.Core.Closure.Finite (HeapTable)
open Silmaril.Semantics.Operational.Environment.Finite (view)
open Silmaril.Languages.Python.Core.Module.Functions (Session TopFunction)

theorem scanHeap_contents (heap : Heap) (address n : Nat) :
    (scanHeap heap n).val.project.contents address = if address < n then heap.contents address else none := by
  induction n with
  | zero => simp [scanHeap, HeapTable.project, HeapTable.empty, view]
  | succ n ih =>
    by_cases same : address = n
    · subst address
      cases found : heap.contents n with
      | none => simpa [scanHeap, found, HeapTable.reserve, HeapTable.project, view] using ih
      | some value => simp [scanHeap, found, HeapTable.bind, HeapTable.reserve, HeapTable.project, view]
    · have sameBound : (address < n + 1) ↔ (address < n) := by omega
      cases found : heap.contents n <;>
        simp [scanHeap, found, HeapTable.bind, HeapTable.reserve, HeapTable.project, view,
          same, AList.lookup_insert_ne, sameBound, show (scanHeap heap n).val.rows.lookup address = _ from ih]

theorem finiteHeap_project (heap : Heap) (bounded : ∀ address, heap.next ≤ address → heap.contents address = none) :
    (finiteHeap heap).project = heap := by
  have next := (scanHeap heap heap.next).property
  have contents : (fun address => view (scanHeap heap heap.next).val.rows address) = heap.contents := by
    funext address
    change (scanHeap heap heap.next).val.project.contents address = heap.contents address
    rw [scanHeap_contents]
    split
    · rfl
    · exact (bounded address (by omega)).symm
  cases heap
  exact congrArg₂ (fun next contents => Heap.mk next contents _ _) next contents

theorem afterPublication_consumed {scope : Source.Scope} (session reached : Session) (table : CodeTable)
    (name : String) (fn : TopFunction) (instruction : Instruction scope) (tail : List (Instruction scope))
    (candidate : AdjacentTupleSite scope) (selected : Selected)
    (published : session.publish table name fn = .ok reached)
    (adjacent : AdjacentTupleSite.check? name instruction = some candidate)
    (direct : candidate.enterTry = false)
    (checked : select (ordinaryLookup reached) table [fn.closure] candidate.site = .ok selected) :
    runPrefix table 2 (.ready session (.publish name fn :: instruction :: tail)) =
      ([], .selectedTupleCall (.start reached selected none) candidate.target tail) := by
  simp [runPrefix, advance, published, afterPublication, adjacent, activatePublication, direct, checked]

theorem stale_direct_fallback {scope : Source.Scope} (table : CodeTable) (session : Session)
    (published substituted : Function) (candidate : AdjacentTupleSite scope) (tail : List (Instruction scope))
    (direct : candidate.enterTry = false) (target : candidate.target = .direct)
    (positional : candidate.site.keywordActuals = none)
    (helper : ordinaryLookup session candidate.site.outer = .ok .assertEqualHelper)
    (inner : ordinaryLookup session candidate.site.inner = .ok (.function substituted))
    (changed : substituted ≠ published) :
    advance table (.afterPublication session published candidate tail) =
      ([], .calling (prepareNestedCall session candidate.destination candidate.site.outer candidate.arguments) tail) := by
  have outside : substituted ∉ [published] := by simpa using changed
  have failed := select_unrecorded (ordinaryLookup session) table [published] candidate.site substituted helper inner outside
  simp [advance, activatePublication, direct, target, failed, positional]

theorem selected_step_project (rows : Core.Closure.Finite.Executor.CodeRows) (session : Session) (selected : Selected)
    (state : Core.Closure.Finite.Executor.State) :
    let concrete := Progress.advance rows.project ⟨session, selected, .finite rows state⟩
    let ordinary := Progress.advance rows.project ⟨session, selected, .ordinary state.project⟩
    concrete.1 = ordinary.1 ∧ concrete.2.active.project = ordinary.2.active.project ∧
      concrete.2.observation? = ordinary.2.observation? := by
  have step := Core.Closure.Finite.Executor.runPrefixWith_project rows session.globals session.classBuilder 1 state
  dsimp only
  have labels := congrArg Prod.fst step
  have projected := congrArg Prod.snd step
  change (Core.Closure.Finite.Executor.runPrefixWith rows session.globals session.classBuilder 1 state).2.project =
    (Core.Closure.Executor.runPrefixWith rows.project session.globals session.classBuilder 1 state.project).2 at projected
  refine ⟨labels, projected, ?_⟩
  simp only [Progress.observation?, Progress.advance, Active.advance, Active.project]
  rw [projected]

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleDispatch
