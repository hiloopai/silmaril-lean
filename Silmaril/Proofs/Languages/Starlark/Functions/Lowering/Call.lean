module

public import Silmaril.Proofs.Languages.Starlark.Functions.Lowering.Atoms
public import Silmaril.Languages.Starlark.Functions.Expressions.Thms
public import Silmaril.Languages.Starlark.Functions.Builtins.Thms
public import Silmaril.Languages.Starlark.Lists.Iteration.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.Lowering.DictionaryUpdate
import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Lowering

open Silmaril.Languages.Starlark (Binding)
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Lowering
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration
  (Cursor Flow acquireIterator finishState map_finishState projectCell_finishState restoreIterators truth)

private theorem packAction (signature : Signature) (bound : BoundArguments) :
    FrameAction (packArgs signature bound) := by
  cases varargs : signature.varargs <;> cases kwargs : signature.kwargs <;>
    simp only [packArgs, varargs, kwargs, pure_bind]
  · exact actionPure _
  · exact actionBind (actionAllocateDict _) fun _ => actionPure _
  · exact actionBind (actionAllocateTuple _) fun _ => actionPure _
  · exact actionBind (actionAllocateTuple _) fun _ =>
      actionBind (actionAllocateDict _) fun _ => actionPure _

private theorem truthCursorFrame (stop : Bool) (cursor : Cursor) :
    FrameIndependent (Builtins.truthCursor stop cursor) := by
  intro state bindings
  conv =>
    lhs
    rw [Builtins.truthCursor]
  conv =>
    rhs
    rw [Builtins.truthCursor]
  cases step : cursor.advance with
  | none => rfl
  | some item =>
    obtain ⟨value, rest⟩ := item
    dsimp only
    rw [frameTruth value state bindings]
    cases tested : truth value state with
    | error => rfl
    | ok flag next =>
      simp only [mapFrame, Outcome.resume]
      by_cases decisive : flag = stop
      · simp only [ite_eq_left decisive]
      · simp only [ite_eq_right decisive]
        exact truthCursorFrame stop rest next bindings
termination_by cursor.remaining
decreasing_by exact Cursor.advance_decreases step

private theorem quantifyAction (id : Builtin) (stop : Bool) (value : Value) :
    FrameAction (Builtins.quantify id stop value) := by
  constructor
  · intro state bindings
    rw [Builtins.quantify, Builtins.quantify]
    cases Builtins.runeView? value with
    | some pair => cases pair; rfl
    | none =>
      rw [(acquireAction value).1 state bindings]
      cases acquireIterator value state with
      | error => rfl
      | ok iterator next =>
        obtain ⟨_, cursor⟩ := iterator
        exact truthCursorFrame stop cursor next bindings
  · intro state
    rw [Builtins.quantify_finishState]
    exact ⟨rfl, rfl⟩

private theorem extendAtAction (address : Address) (source : Value) :
    FrameAction (Builtins.extendAt address source) := by
  unfold Builtins.extendAt
  split
  · exact actionBind (extendListAction address source) fun () => actionPure _
  · exact actionThrow _

private theorem getAtAction (address : Address) (key fallback : Value) :
    FrameAction (Builtins.getAt address key fallback) := by
  constructor
  · intro state bindings
    change Builtins.getAt address key fallback (rebind state bindings) =
      mapFrame (rebind · bindings) (Builtins.getAt address key fallback state)
    simp only [Builtins.getAt, rebind]
    cases Comparison.lookupDictionary state.heap address key with
    | error => rfl
    | ok result => cases result <;> rfl
  · intro state
    unfold Builtins.getAt
    cases Comparison.lookupDictionary state.heap address key with
    | error => exact ⟨rfl, rfl⟩
    | ok result => cases result <;> exact ⟨rfl, rfl⟩

private theorem popAtAction (address : Address) (key : Value) (fallback : Option Value) :
    FrameAction (Builtins.popAt address key fallback) := by
  have edited := eraseDictAction address key
  constructor
  · intro state bindings
    change Builtins.popAt address key fallback (rebind state bindings) =
      mapFrame (rebind · bindings) (Builtins.popAt address key fallback state)
    unfold Builtins.popAt
    rw [edited.1 state bindings]
    simp only [rebind]
    cases eraseDict address key state with
    | error => rfl
    | ok =>
      cases Comparison.lookupDictionary state.heap address key with
      | error => rfl
      | ok found => cases found <;> cases fallback <;> rfl
  · intro state
    have kept := edited.2 state
    unfold Builtins.popAt
    cases edit : eraseDict address key state with
    | error => simpa only [edit, Outcome.resume, finishState] using kept
    | ok =>
      cases Comparison.lookupDictionary state.heap address key with
      | error => exact ⟨rfl, rfl⟩
      | ok found =>
        cases found with
        | some => simpa only [edit, Outcome.resume, finishState] using kept
        | none => cases fallback <;> exact ⟨rfl, rfl⟩

private theorem setDefaultAtAction (address : Address) (key fallback : Value) :
    FrameAction (Builtins.setDefaultAt address key fallback) := by
  have insert : FrameAction (writeDict address key fallback >>= fun () => pure fallback) :=
    actionBind (writeDictAction address key fallback) fun () => actionPure fallback
  constructor
  · intro state bindings
    simp only [Builtins.setDefaultAt, rebind]
    cases Comparison.lookupDictionary state.heap address key with
    | error => rfl
    | ok found =>
      cases found with
      | some => rfl
      | none => exact insert.1 state bindings
  · intro state
    unfold Builtins.setDefaultAt
    cases Comparison.lookupDictionary state.heap address key with
    | error => exact ⟨rfl, rfl⟩
    | ok found =>
      cases found with
      | some => exact ⟨rfl, rfl⟩
      | none => exact insert.2 state

private theorem snapshotFieldsAction (kind : DictSnapshot) (rows : List Entry) :
    FrameAction (Builtins.snapshotFields kind rows) := by
  cases kind with
  | keys | values => exact actionPure _
  | items =>
    rw [Builtins.snapshotFields]
    induction rows with
    | nil => exact actionPure _
    | cons row rows ih =>
      rw [List.mapM_cons]
      exact actionBind (actionAllocateTuple _) fun _ => actionBind ih fun _ => actionPure _

private theorem snapshotAtAction (kind : DictSnapshot) (address : Address) :
    FrameAction (Builtins.snapshotAt kind address) := by
  have allocated (rows : List Entry) := actionBind (snapshotFieldsAction kind rows) actionAllocate
  constructor
  · intro state bindings
    simp only [Builtins.snapshotAt, rebind]
    cases Comparison.dictionaryEntries state.heap address with
    | error => rfl
    | ok rows => exact (allocated rows).1 state bindings
  · intro state
    unfold Builtins.snapshotAt
    cases Comparison.dictionaryEntries state.heap address with
    | error => exact ⟨rfl, rfl⟩
    | ok rows => exact (allocated rows).2 state

private theorem popItemAtAction (address : Address) : FrameAction (Builtins.popItemAt address) := by
  have removed (row : Entry) (rows : List Entry) : FrameAction
      (editCell address (fun _ => .ok (.dict rows)) >>= fun () =>
        allocateTuple [row.key, row.value]) :=
    actionBind (editAction address (fun _ => .ok (.dict rows)))
      fun () => actionAllocateTuple [row.key, row.value]
  constructor
  · intro state bindings
    simp only [Builtins.popItemAt, rebind]
    cases Comparison.dictionaryEntries state.heap address with
    | error => rfl
    | ok rows => cases rows with
      | nil => rfl
      | cons row rows => exact (removed row rows).1 state bindings
  · intro state
    unfold Builtins.popItemAt
    cases Comparison.dictionaryEntries state.heap address with
    | error => exact ⟨rfl, rfl⟩
    | ok rows => cases rows with
      | nil => exact ⟨rfl, rfl⟩
      | cons row rows => exact (removed row rows).2 state

private theorem popListAtAction (address : Address) (index : Option Value) :
    FrameAction (Builtins.popListAt address index) := by
  unfold Builtins.popListAt
  apply actionBind (actionList address)
  intro fields
  apply actionBind (actionExcept _)
  intro position
  exact actionBind (editListAction address _) fun () => actionPure (fields[position.val]'position.isLt)

private theorem insertListAtAction (address : Address) (index value : Value) :
    FrameAction (Builtins.insertListAt address index value) := by
  unfold Builtins.insertListAt
  exact actionBind (actionExcept _) fun _ =>
    actionBind (editListAction address _) fun () => actionPure _

private theorem removeListAtAction (address : Address) (needle : Value) :
    FrameAction (Builtins.removeListAt address needle) := by
  have edit (heap : Heap) : FrameAction
      (editList address (Builtins.removeListFields heap address needle) >>= fun () => pure (Value.scalar .none)) :=
    actionBind (editListAction address _) fun () => actionPure _
  exact ⟨fun state bindings => (edit state.heap).1 state bindings, fun state => (edit state.heap).2 state⟩

private theorem indexListAtAction (address : Address) (needle : Value) (start stop : Option Value) :
    FrameAction (Builtins.indexListAt address needle start stop) :=
  ⟨fun state bindings => (actionExcept (Builtins.listIndexQuery state.heap address needle start stop)).1 state bindings,
    fun state => (actionExcept (Builtins.listIndexQuery state.heap address needle start stop)).2 state⟩

private theorem stringAffixAtAction (kind : StringAffix) (receiver : String) (pattern : Value)
    (start stop : Option Value) : FrameAction (Builtins.stringAffixAt kind receiver pattern start stop) := by
  have tested (heap : Heap) := actionExcept ((Builtins.stringAffixQuery heap kind receiver pattern start stop).map
    fun flag => Value.scalar (.bool flag))
  exact ⟨fun state bindings => (tested state.heap).1 state bindings, fun state => (tested state.heap).2 state⟩

private theorem stringSearchAtAction (kind : StringSearch) (receiver : String) (needle : Value)
    (start stop : Option Value) : FrameAction (Builtins.stringSearchAt kind receiver needle start stop) :=
  actionExcept ((Builtins.stringSearchQuery kind receiver needle start stop).map fun offset =>
    Value.scalar (.int offset))

private theorem stringSplitAtAction (kind : StringSplit) (receiver : String) (sep count : Option Value) :
    FrameAction (Builtins.stringSplitAt kind receiver sep count) :=
  actionBind (actionExcept _) actionAllocate

private theorem stringJoinAtAction (separator : Array UInt8) (source : Value) :
    FrameAction (Builtins.stringJoinAt separator source) := by
  constructor
  · intro state bindings
    simp only [Builtins.stringJoinAt, (acquireAction source).1 state bindings]
    cases acquireIterator source state with
    | error => rfl
    | ok acquired reached =>
      obtain ⟨guard, cursor⟩ := acquired
      cases guard <;> cases query : Builtins.stringJoinQuery separator cursor <;>
        simp only [mapFrame, query] <;> rfl
  · intro state
    rw [Builtins.stringJoinAt_finishState]
    exact ⟨rfl, rfl⟩

private theorem formatAtAction (template : Array UInt8) (actual : Actual) :
    FrameAction (Builtins.formatAt template actual) := by
  have rendered (heap : Heap) := actionExcept (Builtins.formatQuery heap template actual)
  exact ⟨fun state bindings => (rendered state.heap).1 state bindings, fun state => (rendered state.heap).2 state⟩

private theorem lenSetAction (address : Address) : FrameAction (Builtins.lenSetAt address) := by
  constructor
  · intro state bindings
    have flag : (rebind state bindings).setCardinality = state.setCardinality := rfl
    simp only [Builtins.lenSetAt, flag]
    split
    · exact (actionExcept _).1 state bindings
    · rfl
  · intro state
    unfold Builtins.lenSetAt
    split
    · exact (actionExcept _).2 state
    · exact ⟨rfl, rfl⟩

private theorem setAllocateAction (operand : Option Value) : FrameAction (GoSet.Runtime.allocate operand) := by
  constructor
  · intro state bindings
    have same : GoSet.Runtime.constructorCollector (rebind state bindings) =
        GoSet.Runtime.constructorCollector state := rfl
    have heap : (rebind state bindings).heap = state.heap := rfl
    unfold GoSet.Runtime.allocate
    rw [same, heap]
    cases (GoSet.Runtime.project state.heap operand).bind (GoSet.Runtime.constructorCollector state) <;> rfl
  · intro state
    unfold GoSet.Runtime.allocate
    split <;> exact ⟨rfl, rfl⟩

private theorem setEditAction (address : Address) (plan : List Value → Except Error (Option (List Value))) :
    FrameAction (GoSet.Runtime.editMembers address plan) := by
  constructor
  · intro state bindings
    simp only [GoSet.Runtime.editMembers, rebind]
    split <;> rfl
  · intro state
    unfold GoSet.Runtime.editMembers
    split <;> exact ⟨rfl, rfl⟩

private theorem setUpdateAction (address : Address) (operand : Option Value) : FrameAction (GoSet.updateAt address operand) := by
  constructor
  · intro state bindings
    simp only [GoSet.updateAt, rebind]
    repeat' first | rfl | exact (setEditAction address _).1 state bindings | split
  · intro state
    unfold GoSet.updateAt
    repeat' first | exact ⟨rfl, rfl⟩ | exact (setEditAction address _).2 state | split

private theorem setClearAction (address : Address) : FrameAction (GoSet.clearAt address) := by
  constructor
  · intro state bindings
    simp only [GoSet.clearAt, rebind]
    split <;> first | rfl | exact (setEditAction address GoSet.planClear).1 state bindings
  · intro state
    unfold GoSet.clearAt
    split <;> first | exact ⟨rfl, rfl⟩ | exact (setEditAction address GoSet.planClear).2 state

private theorem setPopAction (address : Address) : FrameAction (GoSet.popAt address) := by
  have returns (first : Value) := actionBind (setEditAction address GoSet.planPop) (fun _ => actionPure first)
  constructor
  · intro state bindings
    simp only [GoSet.popAt, rebind]
    split <;> first | rfl | exact (returns _).1 state bindings
  · intro state
    unfold GoSet.popAt
    split <;> first | exact ⟨rfl, rfl⟩ | exact (returns _).2 state

private theorem setUnionAction (address : Address) (operand : Option Value) : FrameAction (GoSet.unionAt address operand) := by
  constructor
  · intro state bindings
    simp only [GoSet.unionAt, rebind]
    split <;> rfl
  · intro state
    unfold GoSet.unionAt
    split <;> exact ⟨rfl, rfl⟩

private theorem setIntersectionAction (address : Address) (operand : Value) : FrameAction (GoSet.intersectionAt address operand) := by
  constructor
  · intro state bindings
    simp only [GoSet.intersectionAt, rebind]
    split <;> rfl
  · intro state
    unfold GoSet.intersectionAt
    split <;> exact ⟨rfl, rfl⟩

private theorem setDifferenceAction (address : Address) (operand : Value) : FrameAction (GoSet.differenceAt address operand) := by
  constructor
  · intro state bindings
    simp only [GoSet.differenceAt, rebind]
    split <;> rfl
  · intro state
    unfold GoSet.differenceAt
    split <;> exact ⟨rfl, rfl⟩

private theorem setSubsetAction (address : Address) (operand : Value) :
    FrameAction (GoSet.subsetAt address operand) := by
  constructor
  · intro state bindings
    simp only [GoSet.subsetAt, rebind]
    split <;> rfl
  · intro state
    unfold GoSet.subsetAt
    split <;> exact ⟨rfl, rfl⟩

private theorem setSupersetAction (address : Address) (operand : Value) :
    FrameAction (GoSet.supersetAt address operand) := by
  constructor
  · intro state bindings
    simp only [GoSet.supersetAt, rebind]
    split <;> rfl
  · intro state
    unfold GoSet.supersetAt
    split <;> exact ⟨rfl, rfl⟩

private theorem setSymmetricDifferenceAction (address : Address) (operand : Value) :
    FrameAction (GoSet.symmetricDifferenceAt address operand) := by
  constructor
  · intro state bindings
    simp only [GoSet.symmetricDifferenceAt, rebind]
    split <;> rfl
  · intro state
    unfold GoSet.symmetricDifferenceAt
    split <;> exact ⟨rfl, rfl⟩

private theorem tupleRowsAction (rows : List (List Value)) : FrameAction (Builtins.allocateTupleRows rows) := by
  induction rows with
  | nil => exact actionPure _
  | cons row rows ih =>
    rw [Builtins.allocateTupleRows]
    exact actionBind (actionAllocateTuple row) fun ref => actionBind ih fun refs => actionPure (ref :: refs)

private theorem scopedCursorAction {α : Type} {act : Meaning α} (action : FrameAction act)
    (guard : Option Address) : FrameAction (fun state =>
      Iteration.restoreIterators state.iterators (act (Iteration.enterIterator state guard))) := by
  constructor
  · intro state bindings
    have entered : Iteration.enterIterator (rebind state bindings) guard =
        rebind (Iteration.enterIterator state guard) bindings := by cases guard <;> rfl
    change Iteration.restoreIterators _ (act (Iteration.enterIterator (rebind state bindings) guard)) =
      mapFrame (rebind · bindings) (Iteration.restoreIterators state.iterators (act (Iteration.enterIterator state guard)))
    rw [entered, action.1]
    cases act (Iteration.enterIterator state guard) <;> rfl
  · intro state
    have kept := action.2 (Iteration.enterIterator state guard)
    change SameScope (finishState (Iteration.restoreIterators state.iterators (act (Iteration.enterIterator state guard)))) state
    cases h : act (Iteration.enterIterator state guard) <;> rw [h] at kept <;> cases guard <;> exact kept

private theorem extremumAction (kind : ExtremumKind) (key : Value → Meaning Value)
    (action : ∀ item, FrameAction (key item)) (input : Builtins.ExtremumInput) :
    FrameAction (Builtins.extremumAt kind key input) := by
  have acquire : FrameAction (Builtins.acquireExtremum kind input) := by
    cases input with
    | positionals => exact actionPure _
    | iterable source =>
      have other (value : Value) : FrameAction (Builtins.acquireExtremumOther kind value) := by
        unfold Builtins.acquireExtremumOther
        constructor
        · intro s bindings
          dsimp only
          rw [(acquireAction value).1 s bindings]
          cases acquireIterator value s with
          | ok pair => cases pair; rfl
          | error e => cases e <;> rfl
        · intro s
          have kept := (acquireAction value).2 s
          cases h : acquireIterator value s with
          | ok pair => cases pair; simpa only [h, finishState] using kept
          | error e => cases e <;> simpa only [h, finishState] using kept
      cases source with
      | dict address =>
        rw [Builtins.acquireExtremum]
        exact actionMap (fun rows => (some address, Iteration.SequentialCursor.counted (.dictKeys rows)))
          ⟨frameDict address, scopeProject address (fun | .dict rows => some rows | _ => none)⟩
      | stringCodepoints => exact actionPure _
      | _ => rw [Builtins.acquireExtremum] <;> first | apply other | intro _ _ eq; cases eq | intro _ eq; cases eq
  have finish (best : Option Builtins.Candidate) : FrameAction (Builtins.finishExtremum kind best) := by
    rcases best with _ | ⟨item, orderKey⟩
    · exact actionThrow _
    · exact actionPure _
  have scan (fuel : Nat) (cursor : Iteration.SequentialCursor) (best : Option Builtins.Candidate) :
      FrameAction (Builtins.scanExtremum kind key fuel cursor best) := by
    induction fuel generalizing cursor best with
    | zero =>
      simp only [Builtins.scanExtremum]
      split
      · exact finish best
      · exact actionThrow _
    | succ fuel ih =>
      simp only [Builtins.scanExtremum]
      split
      next => exact finish best
      next item rest _ =>
        apply actionBind (action item)
        intro orderKey
        constructor
        · intro s bindings
          cases h : Builtins.chooseExtremum kind s.heap (item, orderKey) best with
          | error => simp only [rebind, h]; rfl
          | ok chosen => simpa only [rebind, h] using (ih rest (some chosen)).1 s bindings
        · intro s
          cases h : Builtins.chooseExtremum kind s.heap (item, orderKey) best with
          | error => simp only [h]; exact ⟨rfl, rfl⟩
          | ok chosen => simpa only [h] using (ih rest (some chosen)).2 s
  exact actionBind (next := fun (guard, cursor) s =>
    Iteration.restoreIterators s.iterators (Builtins.scanExtremum kind key Builtins.extremumBudget cursor none
      (Iteration.enterIterator s guard))) acquire (fun (guard, cursor) => scopedCursorAction (scan _ cursor none) guard)

private theorem intCallAction (actual : Actual) : FrameAction (Builtins.intCall actual) := by
  unfold Builtins.intCall
  cases Builtins.intCallResult actual with
  | ok => exact actionPure _
  | error => exact actionThrow _

private theorem floatCallAction (actual : Actual) : FrameAction (Builtins.floatCall actual) := by
  unfold Builtins.floatCall
  cases Builtins.floatCallResult actual with
  | ok => exact actionPure _
  | error => exact actionThrow _

private theorem bytesCallAction (actual : Actual) : FrameAction (Builtins.bytesCall actual) := by
  have read (source : Value) : FrameAction (Builtins.bytesAt source) := by
    have sequence : FrameAction (do
        let (guard, cursor) ← Iteration.acquireIterator source
        fun s => Iteration.restoreIterators s.iterators
          (Builtins.bytesFromCursor cursor (Iteration.enterIterator s guard))) :=
      actionBind (acquireAction source) fun (guard, cursor) => scopedCursorAction (actionExcept _) guard
    cases source <;> first | exact sequence | exact actionPure _ | exact actionThrow _ | exact actionExcept _
  exact actionBind (actionExcept _) read

private theorem catchBareAction (actual : Actual) : FrameAction (Builtins.Catch.withoutDispatch actual) :=
  actionExcept _

private theorem matchesCallAction (actual : Actual) : FrameAction (Builtins.Matches.call actual) :=
  actionExcept _

private theorem moduleCallAction (actual : Actual) : FrameAction (Builtins.ModuleObject.call actual) := by
  constructor
  · intro s f
    cases h : Builtins.ModuleObject.unpack actual with
    | error => simp [Builtins.ModuleObject.call, h, mapFrame]
    | ok pair => cases pair; simp [Builtins.ModuleObject.call, Builtins.ModuleObject.allocate, h, rebind, mapFrame]
  · intro s
    cases h : Builtins.ModuleObject.unpack actual with
    | error => simp [Builtins.ModuleObject.call, h, finishState, SameScope]
    | ok pair => cases pair; simp [Builtins.ModuleObject.call, Builtins.ModuleObject.allocate, h, finishState, SameScope]

private theorem hostObjectAction (kind : HostObjectKind) : FrameAction (Builtins.HostObject.allocateEmpty kind) := by
  exact ⟨fun _ _ => rfl, fun _ => by simp [Builtins.HostObject.allocateEmpty, finishState, SameScope]⟩

private theorem typeAction (value : Value) : FrameAction (Builtins.typeAt value) := by
  exact ⟨fun _ _ => rfl, fun _ => by simp [Builtins.typeAt, finishState, SameScope]⟩

private theorem freezeCallAction (actual : Actual) : FrameAction (Builtins.Freeze.call actual) := by
  constructor
  · intro s f
    cases h : Builtins.Freeze.unpack actual with
    | error => simp [Builtins.Freeze.call, h, mapFrame]
    | ok v =>
      cases addr : v.address? with
      | none => simp [Builtins.Freeze.call, h, Builtins.Freeze.valueAt, addr, mapFrame]
      | some a =>
        cases check : Builtins.Freeze.admit s.heap a with
        | error => simp [Builtins.Freeze.call, h, Builtins.Freeze.valueAt, addr, rebind, check, mapFrame]
        | ok u => cases u; simp [Builtins.Freeze.call, h, Builtins.Freeze.valueAt, addr, rebind,
            check, mapFrame, State.freeze]
  · intro s
    cases h : Builtins.Freeze.unpack actual with
    | error => simp [Builtins.Freeze.call, h, finishState, SameScope]
    | ok v =>
      cases addr : v.address? with
      | none => simp [Builtins.Freeze.call, h, Builtins.Freeze.valueAt, addr, finishState, SameScope]
      | some a =>
        cases check : Builtins.Freeze.admit s.heap a with
        | error => simp [Builtins.Freeze.call, h, Builtins.Freeze.valueAt, addr, check, finishState, SameScope]
        | ok u => cases u; simp [Builtins.Freeze.call, h, Builtins.Freeze.valueAt, addr,
            check, State.freeze, finishState, SameScope]

private theorem reportCallAction (actual : Actual) : FrameAction (Builtins.Report.call actual) := by
  rcases actual with ⟨args, keywords⟩
  rcases args with _ | ⟨value, _ | ⟨second, rest⟩⟩
  · exact actionThrow _
  · constructor
    · intro state bindings
      simp only [Builtins.Report.call, rebind]
      cases Builtins.Report.payload state.heap value with
      | error => rfl
      | ok bytes =>
        cases hs : state.reports with
        | none => simp [Builtins.Report.emit, hs, mapFrame]
        | some trace =>
          by_cases bound : trace.size < Builtins.Report.limit <;>
            simp [Builtins.Report.emit, hs, bound, mapFrame]
    · intro state
      simp only [Builtins.Report.call]
      cases Builtins.Report.payload state.heap value with
      | error => exact ⟨rfl, rfl⟩
      | ok bytes =>
        cases hs : state.reports with
        | none => simp [Builtins.Report.emit, hs, SameScope, Iteration.finishState]
        | some trace =>
          by_cases bound : trace.size < Builtins.Report.limit <;>
            simp [Builtins.Report.emit, hs, bound, SameScope, Iteration.finishState]
  · exact actionThrow _

private theorem printCallAction (actual : Actual) : FrameAction (Builtins.Print.Native.call actual) := by
  constructor
  · intro state bindings
    simp only [Builtins.Print.Native.call, Builtins.Print.Delivery.deliver, rebind]
    cases Builtins.Print.prepare state.heap actual with
    | error => simp [Builtins.Print.Native.asOutcome, mapFrame]
    | ok bytes =>
      cases ht : state.printTrace with
      | none => simp [ht, Builtins.Print.Native.asOutcome, mapFrame]
      | some trace =>
        by_cases room : trace.size < Builtins.Print.Delivery.eventLimit <;>
          simp [ht, room, Builtins.Print.Native.asOutcome, mapFrame]
  · intro state
    simp only [Builtins.Print.Native.call, Builtins.Print.Delivery.deliver]
    cases Builtins.Print.prepare state.heap actual with
    | error => exact ⟨rfl, rfl⟩
    | ok bytes =>
      cases state.printTrace with
      | none => exact ⟨rfl, rfl⟩
      | some trace =>
        by_cases room : trace.size < Builtins.Print.Delivery.eventLimit <;>
          simp [room, Builtins.Print.Native.asOutcome, SameScope, Iteration.finishState]

private theorem failCallAction (actual : Actual) : FrameAction (Builtins.failCall actual) := by
  constructor
  · intro state bindings
    simp only [Builtins.failCall, rebind]
    cases (Builtins.failSeparator none actual.keywords >>= fun sep =>
      Builtins.failWrite state.heap sep Builtins.failPrefix true actual.positional) <;> rfl
  · intro state
    unfold Builtins.failCall
    cases (Builtins.failSeparator none actual.keywords >>= fun sep =>
      Builtins.failWrite state.heap sep Builtins.failPrefix true actual.positional) <;> exact ⟨rfl, rfl⟩

private theorem extremumCallAction (kind : ExtremumKind) (actual : Actual) :
    FrameAction (Builtins.extremumCall kind actual) := by
  unfold Builtins.extremumCall
  rcases Builtins.unpackExtremum kind actual with error | ⟨input, _ | key⟩
  · exact actionThrow _
  · exact extremumAction kind pure actionPure input
  · exact actionThrow _

private theorem enumerateAction (source : Value) (start : Option Value) : FrameAction (Builtins.enumerateAt source start) := by
  have setup : FrameAction (Builtins.acquireEnumerate source) := by
    cases source <;> simp only [Builtins.acquireEnumerate.eq_def]
    all_goals first | exact actionPure _ | exact actionMap _ (acquireAction _)
  unfold Builtins.enumerateAt
  split
  next =>
    cases Builtins.enumerateStart start with
    | error => exact actionThrow _
    | ok index =>
      apply actionBind setup
      rintro ⟨guard, cursor⟩
      apply scopedCursorAction (guard := guard)
      cases cursor with
      | counted cursor =>
        change FrameAction (Builtins.enumerateCursor index cursor)
        unfold Builtins.enumerateCursor
        split
        · exact actionBind (tupleRowsAction _) actionAllocate
        · exact actionThrow _
      | runes ordinal cursor =>
        rcases scan : (Iteration.SequentialCursor.runes ordinal cursor).boundedPrefix Builtins.enumerateLimit with ⟨values, tail⟩
        simp only [Builtins.enumerateSequential, scan]
        split
        · exact actionBind (tupleRowsAction _) actionAllocate
        · exact actionThrow _
  next => exact actionThrow _

private theorem zipAcquireAction (position : Nat) (values : List Value) :
    FrameAction (Builtins.zipAcquire position values) := by
  induction values generalizing position with
  | nil => exact actionPure _
  | cons value rest ih =>
    rw [Builtins.zipAcquire]
    split
    · have setup : FrameAction (Builtins.acquireZipColumn value) := by
        cases value <;> simp only [Builtins.acquireZipColumn.eq_def]
        all_goals first | exact actionPure _ | exact actionMap _ (acquireAction _)
      apply actionBind setup
      rintro ⟨guard, cursor⟩
      refine actionBind (act := fun state => Builtins.zipAcquire (position + 1) rest
        (Iteration.enterIterator state guard)) ?_ (fun cursors => actionPure (cursor :: cursors))
      cases guard with
      | none => exact ih (position + 1)
      | some address =>
        exact ⟨fun state bindings => (ih (position + 1)).1 (Iteration.pushIterator state address) bindings,
          fun state => (ih (position + 1)).2 (Iteration.pushIterator state address)⟩
    · exact actionThrow _

private theorem zipAction (values : List Value) : FrameAction (Builtins.zipAt values) := by
  unfold Builtins.zipAt
  apply scopedCursorAction (guard := none)
  apply actionBind (zipAcquireAction 1 values)
  intro columns
  cases schedule : Builtins.zipCountedColumns columns with
  | some cursors =>
    simp only [Builtins.zipSequentialRows, schedule, Builtins.zipRows]
    split
    · exact actionBind (tupleRowsAction _) actionAllocate
    · exact actionThrow _
  | none =>
    rcases scan : Iteration.scanSequentialRows Builtins.zipLimit columns with ⟨rows, stop⟩
    cases stop <;> simp only [Builtins.zipSequentialRows, schedule, scan]
    all_goals first | exact actionBind (tupleRowsAction _) actionAllocate | exact actionThrow _

private theorem reversedAction (source : Value) : FrameAction (Builtins.reversedAt source) := by
  have counted : FrameAction (Builtins.acquireReversed source) := by
    cases source <;> simp only [Builtins.acquireReversed.eq_def]
    all_goals try exact acquireAction _
    exact actionMap (fun rows => (some _, Cursor.dictKeys rows))
      ⟨frameDict _, scopeProject _ (fun | .dict rows => some rows | _ => none)⟩
  have acquire : FrameAction (Builtins.acquireReversedSequential source) := by
    cases source <;> simp only [Builtins.acquireReversedSequential.eq_def]
    all_goals first | exact actionPure _ | exact actionMap _ counted
  unfold Builtins.reversedAt
  split
  · apply actionBind acquire
    rintro ⟨guard, cursor⟩
    apply scopedCursorAction _ guard
    cases cursor with
    | counted cursor =>
      change FrameAction (Builtins.reverseCursor cursor)
      unfold Builtins.reverseCursor
      split
      · exact actionAllocate _
      · exact actionThrow _
    | runes ordinal cursor =>
      rcases scan : (Iteration.SequentialCursor.runes ordinal cursor).boundedPrefix Builtins.reversedLimit with ⟨values, tail⟩
      simp only [Builtins.reverseSequential, scan]
      split
      · exact actionAllocate _
      · exact actionThrow _
  · exact actionThrow _

private theorem sortedCursorAction (reverse : Bool) (cursor : Cursor) :
    FrameAction (Builtins.sortedCursor reverse cursor) := by
  constructor
  · intro state bindings
    simp only [Builtins.sortedCursor, Builtins.sortedItems, rebind]
    split
    · cases StableSort.sort (Builtins.sortedBefore state.heap reverse) cursor.collect with
      | mk values fault => cases fault <;> rfl
    · rfl
  · intro state
    unfold Builtins.sortedCursor
    split
    · unfold Builtins.sortedItems
      cases StableSort.sort (Builtins.sortedBefore state.heap reverse) cursor.collect with
      | mk values fault => cases fault <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

private theorem withSortRunesAction (cursor : Iteration.SequentialCursor) (use : List Value → Meaning Value)
    (action : ∀ items, FrameAction (use items)) : FrameAction (Builtins.withSortRunes cursor use) := by
  rcases scan : cursor.boundedPrefix Builtins.sortedLimit with ⟨items, tail⟩
  have atState (s : State) : Builtins.withSortRunes cursor use s =
      if tail.exhausted then Iteration.restoreIterators s.iterators (use items s)
      else .error (.sortedSequentialLimit Builtins.sortedLimit) s := by
    simp only [Builtins.withSortRunes, scan]
  cases ended : tail.exhausted with
  | false =>
    rw [show Builtins.withSortRunes cursor use = throw (.sortedSequentialLimit Builtins.sortedLimit) from
      funext (fun s => by
        change Builtins.withSortRunes cursor use s = .error (.sortedSequentialLimit Builtins.sortedLimit) s
        simpa only [ended, Bool.false_eq_true, ite_false] using atState s)]
    exact actionThrow _
  | true =>
    rw [show Builtins.withSortRunes cursor use = fun s => Iteration.restoreIterators s.iterators (use items s) from
      funext (fun s => by simpa only [ended, ite_true] using atState s)]
    exact scopedCursorAction (action items) none

private theorem sortedItemsAction (reverse : Bool) (items : List Value) : FrameAction (Builtins.sortedItems reverse items) := by
  constructor
  · intro s f
    simp only [Builtins.sortedItems, rebind]
    split <;> rfl
  · intro s
    unfold Builtins.sortedItems
    split <;> exact ⟨rfl, rfl⟩

private theorem sortedCallAction (actual : Actual) : FrameAction (Builtins.sortedCall actual) := by
  unfold Builtins.sortedCall
  cases Builtins.sortedArgs actual with
  | error => exact actionThrow _
  | ok pair =>
    obtain ⟨source, reverse⟩ := pair
    cases setup : Builtins.sortRuneSource source <;> simp only [Builtins.sortedAt, setup]
    · apply actionBind (acquireAction source)
      rintro ⟨guard, cursor⟩
      exact scopedCursorAction (sortedCursorAction reverse cursor) guard
    · exact withSortRunesAction _ _ (sortedItemsAction reverse)

private theorem constructDictAction (actual : Actual) : FrameAction (Builtins.constructDict actual) := by
  constructor
  · intro s f
    unfold Builtins.constructDict
    split
    · rfl
    · have staged : Builtins.dictBuilder (rebind s f) = rebind (Builtins.dictBuilder s) f := rfl
      change Builtins.commitDictBuilder (rebind s f)
        (Builtins.updateCall s.heap.size actual (Builtins.dictBuilder (rebind s f))) = _
      rw [staged, (updateCallAction s.heap.size actual).1]
      cases Builtins.updateCall s.heap.size actual (Builtins.dictBuilder s) with
      | error => rfl
      | ok value built =>
        simp only [mapFrame, Builtins.commitDictBuilder]
        have entries := (actionDict s.heap.size).1 built f
        change dictEntries s.heap.size (rebind built f) = mapFrame (rebind · f) (dictEntries s.heap.size built) at entries
        change (match dictEntries s.heap.size (rebind built f) with
          | .error error _ => (EStateM.Result.error error (rebind s f) : Outcome Value)
          | .ok rows _ => allocateDict rows (rebind s f)) = _
        rw [entries]
        cases dictEntries s.heap.size built <;> rfl
  · intro s
    unfold Builtins.constructDict
    split
    · exact ⟨rfl, rfl⟩
    · cases Builtins.updateCall s.heap.size actual (Builtins.dictBuilder s) with
      | error => exact ⟨rfl, rfl⟩
      | ok value built =>
        simp only [Builtins.commitDictBuilder]
        cases dictEntries s.heap.size built <;> exact ⟨rfl, rfl⟩

private theorem builtinAction (id : Builtin) (actual : Actual) :
    FrameAction (Builtins.invoke id actual) := by
  have truthAction (value : Value) : FrameAction (Iteration.truth value) := by
    cases value with
    | list => exact actionMap _ (actionList _)
    | tuple => exact actionMap _ (actionTuple _)
    | dict => exact actionMap _ (actionDict _)
    | set => exact actionThrow _
    | _ => exact actionPure _
  have itemsAction (id : Builtin) (value : Value) : FrameAction (Builtins.items id value) := by
    cases value with
    | list => exact actionMap Prod.snd (actionMap _ (actionList _))
    | tuple => exact actionMap Prod.snd (actionMap _ (actionTuple _))
    | dict => exact actionMap Prod.snd (actionMap _ (actionDict _))
    | range | stringElems | stringElemOrds => exact actionPure _
    | stringCodepoints =>
      by_cases h : id = .len
      · simpa only [Builtins.items, ite_eq_left h] using actionThrow _
      · simpa only [Builtins.items, ite_eq_right h] using actionPure _
    | bytesElems =>
      by_cases h : id = .list
      · simpa only [Builtins.items, ite_eq_left h] using actionExcept _
      · simpa only [Builtins.items, ite_eq_right h] using actionThrow _
    | _ => exact actionThrow _
  obtain ⟨positional, keywords⟩ := actual
  unfold Builtins.invoke
  cases keywords with
  | cons entry rest =>
    cases entry
    cases id <;> first | exact actionThrow _ | exact updateCallAction _ _ | exact formatAtAction _ _ |
      exact sortedCallAction _ | exact constructDictAction _ | exact extremumCallAction _ _ | exact intCallAction _ |
      exact floatCallAction _ | exact bytesCallAction _ | exact failCallAction _ | exact printCallAction _ |
      (rename_i host; cases host <;> first
        | exact actionThrow _ | exact reportCallAction _ | exact catchBareAction _ | exact matchesCallAction _
        | exact freezeCallAction _ | exact moduleCallAction _)
  | nil =>
    cases positional with
    | nil =>
      cases id with
      | bool => exact actionPure _
      | list => exact actionAllocate _
      | tuple => exact actionAllocateTuple _
      | dict => exact constructDictAction _
      | zip => exact zipAction []
      | sorted => exact sortedCallAction ⟨[], []⟩
      | extremum => exact extremumCallAction _ ⟨[], []⟩
      | intConvert => exact intCallAction ⟨[], []⟩
      | floatConvert => exact floatCallAction ⟨[], []⟩
      | bytesConvert => exact bytesCallAction ⟨[], []⟩
      | fail => exact failCallAction ⟨[], []⟩
      | print => exact printCallAction ⟨[], []⟩
      | host host => cases host <;> first
          | exact actionThrow _ | exact matchesCallAction _ | exact freezeCallAction _ | exact moduleCallAction _
          | exact hostObjectAction _
      | set => exact setAllocateAction none
      | setClear => exact setClearAction _
      | setPop => exact setPopAction _
      | setUnion => exact setUnionAction _ none
      | setUpdate => exact setUpdateAction _ none
      | listClear => exact actionBind (editListAction _ _) fun () => actionPure _
      | listPop => exact popListAtAction _ none
      | dictClear => exact actionBind (editAction _ _) fun () => actionPure _
      | dictPopItem => exact popItemAtAction _
      | dictUpdate => exact updateCallAction _ _
      | stringFormat => exact formatAtAction _ _
      | dictSnapshot => exact snapshotAtAction _ _
      | stringSplit => exact stringSplitAtAction _ _ none none
      | stringSplitLines => exact actionBind (actionExcept _) actionAllocate
      | stringStrip => exact actionExcept _
      | stringIsSpace | stringCharacter | stringCase | stringElems | stringElemOrds | stringCodepoints | bytesElems => exact actionPure _
      | stringCaseConversion => exact actionExcept _
      | _ => exact actionThrow _
    | cons value rest =>
      cases rest with
      | cons second tail =>
        cases id with
        | zip => exact zipAction (value :: second :: tail)
        | dict => exact constructDictAction _
        | sorted => exact sortedCallAction ⟨value :: second :: tail, []⟩
        | extremum => exact extremumCallAction _ ⟨value :: second :: tail, []⟩
        | intConvert => exact intCallAction ⟨value :: second :: tail, []⟩
        | floatConvert => exact floatCallAction ⟨value :: second :: tail, []⟩
        | bytesConvert => exact bytesCallAction ⟨value :: second :: tail, []⟩
        | fail => exact failCallAction ⟨value :: second :: tail, []⟩
        | print => exact printCallAction ⟨value :: second :: tail, []⟩
        | host host =>
          cases host <;> cases tail <;> first
            | exact actionExcept _ | exact actionThrow _ | exact freezeCallAction _ | exact moduleCallAction _
        | enumerate =>
          cases tail with
          | nil => exact enumerateAction value (some second)
          | cons => exact actionThrow _
        | dictGet => cases tail <;> first | exact getAtAction _ _ _ | exact actionThrow _
        | dictPop => cases tail <;> first | exact popAtAction _ _ (some second) | exact actionThrow _
        | dictSetDefault => cases tail <;> first | exact setDefaultAtAction _ _ _ | exact actionThrow _
        | listInsert => cases tail <;> first | exact insertListAtAction _ _ _ | exact actionThrow _
        | listIndex =>
          rcases tail with _ | ⟨last, _ | _⟩
          · exact indexListAtAction _ _ (some second) none
          · exact indexListAtAction _ _ (some second) (some last)
          · exact actionThrow _
        | stringAffix =>
          rcases tail with _ | ⟨last, _ | _⟩
          · exact stringAffixAtAction _ _ _ (some second) none
          · exact stringAffixAtAction _ _ _ (some second) (some last)
          · exact actionThrow _
        | stringSearch =>
          rcases tail with _ | ⟨last, _ | _⟩
          · exact stringSearchAtAction _ _ _ (some second) none
          · exact stringSearchAtAction _ _ _ (some second) (some last)
          · exact actionThrow _
        | stringSplit =>
          cases tail with
          | nil => exact stringSplitAtAction _ _ (some value) (some second)
          | cons => exact actionThrow _
        | stringReplace =>
          rcases tail with _ | ⟨count, _ | _⟩
          · exact actionExcept _
          · exact actionExcept _
          · exact actionThrow _
        | stringFormat => exact formatAtAction _ _
        | _ => first | exact actionThrow _ | exact actionExcept _
      | nil =>
        cases id with
        | bool => exact actionMap _ (truthAction value)
        | len =>
          cases value <;> first | exact actionPure _ | exact lenSetAction _ | exact actionMap _ (itemsAction _ _)
        | type => exact typeAction value
        | hash | ord => exact actionExcept _
        | list => exact actionBind (itemsAction _ _) actionAllocate
        | tuple => exact actionBind (itemsAction _ _) actionAllocateTuple
        | set => exact setAllocateAction (some value)
        | range => exact actionExcept _
        | abs =>
          cases value with
          | scalar v => cases v <;> first | exact actionPure _ | exact actionThrow _
          | _ => exact actionThrow _
        | any | all => exact quantifyAction _ _ _
        | enumerate => exact enumerateAction value none
        | reversed => exact reversedAction value
        | zip => exact zipAction [value]
        | dict => exact constructDictAction _
        | sorted => exact sortedCallAction ⟨[value], []⟩
        | extremum => exact extremumCallAction _ ⟨[value], []⟩
        | intConvert => exact intCallAction ⟨[value], []⟩
        | floatConvert => exact floatCallAction ⟨[value], []⟩
        | bytesConvert => exact bytesCallAction ⟨[value], []⟩
        | fail => exact failCallAction ⟨[value], []⟩
        | print => exact printCallAction ⟨[value], []⟩
        | host host => cases host <;> first
            | exact actionThrow _ | exact reportCallAction _ | exact catchBareAction _ | exact matchesCallAction _
            | exact freezeCallAction _ | exact moduleCallAction _
        | setAdd | setDiscard | setRemove => exact setEditAction _ _
        | setUnion => exact setUnionAction _ (some _)
        | setUpdate => exact setUpdateAction _ (some _)
        | setIntersection => exact setIntersectionAction _ _
        | setDifference => exact setDifferenceAction _ _
        | setSymmetricDifference => exact setSymmetricDifferenceAction _ _
        | setSuperset => exact setSupersetAction _ _
        | setSubset => exact setSubsetAction _ _
        | listAppend => exact appendMethodAction _ _
        | listExtend => exact extendAtAction _ _
        | listPop => exact popListAtAction _ (some value)
        | listRemove => exact removeListAtAction _ _
        | listIndex => exact indexListAtAction _ _ none none
        | stringAffix => exact stringAffixAtAction _ _ _ none none
        | stringSearch => exact stringSearchAtAction _ _ _ none none
        | boundSearch => exact actionThrow _
        | stringRemoveAffix => exact actionExcept _
        | stringSplit => exact stringSplitAtAction _ _ (some value) none
        | stringSplitLines => exact actionBind (actionExcept _) actionAllocate
        | stringRender kind =>
          have rendered (heap : Heap) := actionExcept (Builtins.stringRenderCallIn heap kind value)
          exact ⟨fun state bindings => (rendered state.heap).1 state bindings, fun state => (rendered state.heap).2 state⟩
        | stringJoin => exact stringJoinAtAction _ _
        | stringStrip => exact actionExcept _
        | stringPartition =>
          exact actionBind (actionExcept _) fun fields =>
            actionAllocateTuple [.string fields.1, .string fields.2.1, .string fields.2.2]
        | dictGet => exact getAtAction _ _ _
        | dictPop => exact popAtAction _ _ none
        | dictSetDefault => exact setDefaultAtAction _ _ _
        | dictUpdate => exact updateCallAction _ _
        | stringFormat => exact formatAtAction _ _
        | setClear | setPop | listClear | dictClear | dictPopItem | dictSnapshot | listInsert | stringReplace
        | stringIsSpace | stringCharacter | stringCase | stringCaseConversion | stringElems | stringElemOrds | stringCodepoints | bytesElems =>
          exact actionThrow _

private def transportPlan (bindings : Binding → Option Value) {available : List DeclarationId} :
    Outcome (CallPlan available) → Outcome (CallPlan available)
  | .ok (.closure plan) s => .ok (.closure plan) s
  | .ok (.builtin id actual) s => .ok (.builtin id actual) (rebind s bindings)
  | .error error s => .error error (rebind s bindings)

private theorem starFrame (star : Option Value) : FrameAction (expandStar star) := by
  cases star with
  | none => exact actionPure _
  | some value =>
    cases value with
    | list => exact actionList _
    | tuple => exact actionTuple _
    | dict => exact actionMap _ (actionDict _)
    | range | stringElems | stringElemOrds => exact actionPure _
    | _ => exact actionThrow _

private theorem starStarFrame (starStar : Option Value) : FrameAction (expandStarStar starStar) := by
  cases starStar with
  | none => exact actionPure _
  | some value =>
    cases value with
    | dict => exact actionBind (actionDict _) fun _ => actionExcept _
    | _ => exact actionThrow _

private theorem expand_frame (args : EvaluatedArguments) : FrameIndependent args.expand :=
  frameBind (starStarFrame _).1 fun keys =>
    frameBind (starFrame _).1 fun values => framePure (Actual.mk (args.positional ++ values) (args.keywords ++ keys))

private theorem star_state (star : Option Value) (s : State) :
    finishState (expandStar star s) = s := by
  cases star with
  | none => rfl
  | some value =>
    cases value with
    | list | tuple => rw [expandStar]; exact projectCell_finishState _ _ s
    | dict => rw [expandStar, map_finishState]; exact projectCell_finishState _ _ s
    | _ => rfl

private theorem starStar_state (starStar : Option Value) (s : State) :
    finishState (expandStarStar starStar s) = s := by
  cases starStar with
  | none => rfl
  | some value =>
    cases value with
    | dict address =>
      simp only [expandStarStar, bind, EStateM.bind]
      have same : finishState (dictEntries address s) = s := projectCell_finishState _ _ s
      cases h : dictEntries address s with
      | error error next =>
        rw [h] at same
        change finishState (.error error next : Outcome (List Entry)) = s at same
        change next = s at same
        exact same
      | ok entries next =>
        rw [h] at same
        change next = s at same
        subst next
        have kept (out : Except Error (List (String × Value))) :
            finishState (fromExcept out s) = s := by cases out <;> rfl
        exact kept _
    | _ => rfl

private theorem expands_state {s : State} {args : EvaluatedArguments} {out : Outcome Actual}
    (h : Expands args s out) : finishState out = s := by
  cases h with
  | mappingError failed =>
    have same := starStar_state args.starStar s
    rw [failed] at same
    exact same
  | @spreadError keys next final error read failed =>
    have first := starStar_state args.starStar s
    have last := star_state args.star next
    rw [read] at first
    rw [(expandsStar_iff_expandStar _ _ _).mp failed] at last
    exact last.trans first
  | @success keys values next final read succeeded =>
    have first := starStar_state args.starStar s
    have last := star_state args.star next
    rw [read] at first
    rw [(expandsStar_iff_expandStar _ _ _).mp succeeded] at last
    exact last.trans first

private theorem prepare_frame (program : Program) (available : List DeclarationId)
    (actual : Actual) (callee : Value) (s : State) (f : Binding → Option Value) :
    prepareExpanded program available actual callee (rebind s f) =
      transportPlan f (prepareExpanded program available actual callee s) := by
  cases callee with
  | function address =>
    simp only [prepareExpanded, bind, EStateM.bind]
    have get := frameProject address (fun | .function c => some c | _ => none) s f
    change getClosure address (rebind s f) = mapFrame (rebind · f) (getClosure address s) at get
    rw [get]
    cases getClosure address s with
    | error => rfl
    | ok closure u =>
      dsimp only [mapFrame]
      cases program[closure.declaration]? with
      | none => rfl
      | some declaration =>
        cases activationPermit program.size available closure.declaration with
        | error => rfl
        | ok permit =>
          have first (t : State) : fromExcept (.ok permit : Except Error _) t = .ok permit t := rfl
          simp only [first, EStateM.bind]
          let bound := declaration.bind closure.defaults actual
          have kept := frameFromExcept bound u f
          change fromExcept bound (rebind u f) = _ at kept
          rw [kept]
          cases fromExcept bound u with
          | error => rfl
          | ok assigned v =>
            simp only [mapFrame]
            rw [(packAction declaration.signature assigned).1 v f]
            cases packArgs declaration.signature assigned v <;> rfl
  | builtin id =>
    cases id with
    | boundSearch address kind text =>
      let plan := CallPlan.builtin (available := available) (.stringSearch kind text) actual
      let err : Error := if s.heap[address]?.isNone then .danglingAddress address else .wrongCellKind address
      change (if s.heap.checkBoundSearch address kind text then .ok plan (rebind s f) else .error err (rebind s f)) =
        transportPlan f (if s.heap.checkBoundSearch address kind text then .ok plan s else .error err s)
      split <;> rfl
    | _ => rfl
  | _ => rfl

private theorem prepare_scope (program : Program) (available : List DeclarationId)
    (actual : Actual) (callee : Value) (s : State) :
    match prepareExpanded program available actual callee s with
    | .ok (.closure _) _ => True
    | .ok (.builtin _ _) t | .error _ t => SameScope t s := by
  cases callee with
  | function address =>
    simp only [prepareExpanded, bind, EStateM.bind]
    have kept := scopeProject address (fun | .function c => some c | _ => none) s
    change SameScope (finishState (getClosure address s)) s at kept
    cases he : getClosure address s with
    | error error next =>
      simpa only [he, finishState] using kept
    | ok closure next =>
      rw [he] at kept
      dsimp only
      cases entry : program[closure.declaration]? with
      | none => exact kept
      | some declaration =>
        cases activationPermit program.size available closure.declaration with
        | error => exact kept
        | ok permit =>
          have first (t : State) : fromExcept (.ok permit : Except Error _) t = .ok permit t := rfl
          simp only [first, EStateM.bind]
          cases boundResult : declaration.bind closure.defaults actual with
          | error => exact kept
          | ok bound =>
            simp only [fromExcept, pure, EStateM.pure]
            have packed := (packAction declaration.signature bound).2 next
            cases hp : packArgs declaration.signature bound next with
            | error err final =>
              rw [hp] at packed
              exact ⟨packed.1.trans kept.1, packed.2.trans kept.2⟩
            | ok => trivial
  | builtin id =>
    cases id with
    | boundSearch address kind text =>
      let plan := CallPlan.builtin (available := available) (.stringSearch kind text) actual
      let err : Error := if s.heap[address]?.isNone then .danglingAddress address else .wrongCellKind address
      change (match (if s.heap.checkBoundSearch address kind text then EStateM.Result.ok plan s
          else EStateM.Result.error err s) with
        | .ok (.closure _) _ => True
        | .ok (.builtin _ _) t | .error _ t => SameScope t s)
      cases s.heap.checkBoundSearch address kind text <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

private theorem primitiveAction (program : Program) (id : Builtin) (args : Actual) :
    FrameAction (Builtins.CallableRender.invoke program id args) := by
  constructor
  · intro s f
    have unchanged : Builtins.CallableRender.selected (rebind s f) id args =
        Builtins.CallableRender.selected s id args := rfl
    unfold Builtins.CallableRender.invoke
    rw [unchanged]
    split
    · change fromExcept (Builtins.CallableRender.render program s.heap _ _) (rebind s f) = _
      cases Builtins.CallableRender.render program s.heap _ _ <;> rfl
    · exact (builtinAction id args).1 s f
  · intro s
    unfold Builtins.CallableRender.invoke
    split
    · cases Builtins.CallableRender.render program s.heap _ _ <;> exact ⟨rfl, rfl⟩
    · exact (builtinAction id args).2 s

private theorem primitiveDispatchAction (program : Program) (available : List DeclarationId)
    (body : ClosureMeaning available) (callee : Value) (actual : Actual) :
    FrameAction (denoteDispatchUsing program available body (Builtins.CallableRender.invoke program) callee actual) := by
  constructor
  · intro s f
    unfold denoteDispatchUsing
    rw [prepare_frame]
    cases prepareExpanded program available actual callee s with
    | error => rfl
    | ok plan next =>
      cases plan with
      | builtin id args => exact (primitiveAction program id args).1 next f
      | closure plan =>
        simp only [transportPlan]
        cases body plan next <;> rfl
  · intro s
    unfold denoteDispatchUsing
    have keep := prepare_scope program available actual callee s
    cases h : prepareExpanded program available actual callee s with
    | error => simpa only [h, finishState] using keep
    | ok plan next =>
      cases plan with
      | builtin id args =>
        rw [h] at keep
        exact ⟨((primitiveAction program id args).2 next).1.trans keep.1,
          ((primitiveAction program id args).2 next).2.trans keep.2⟩
      | closure plan =>
        dsimp only
        cases body plan next <;> exact ⟨rfl, rfl⟩

private theorem unaryAction (program : Program) (available : List DeclarationId) (body : ClosureMeaning available)
    (key item : Value) : FrameAction (denoteUnary program available body key item) :=
  primitiveDispatchAction program available body key ⟨[item], []⟩

private theorem catchAction (program : Program) (callback : Value → Meaning Value)
    (act : ∀ fn, FrameAction (callback fn)) (actual : Actual) :
    FrameAction (Builtins.Catch.runWith (Builtins.Catch.linkedErrorBytes? program) callback actual) := by
  let observe := Builtins.Catch.linkedErrorBytes? program
  constructor
  · intro state bindings
    unfold Builtins.Catch.runWith
    cases Builtins.Catch.unpack actual with
    | error => rfl
    | ok fn =>
      have stable : observe (rebind state bindings) = observe state := by
        funext fault
        cases fault <;> rfl
      change Builtins.Catch.finishWith (observe (rebind state bindings))
        (restoreIterators state.iterators (callback fn (rebind state bindings))) =
        mapFrame (rebind · bindings) (Builtins.Catch.finishWith (observe state)
          (restoreIterators state.iterators (callback fn state)))
      rw [stable, (act fn).1 state bindings]
      cases callback fn state with
      | ok => rfl
      | error err reached =>
        cases text : observe state err with
        | none => simp [mapFrame, restoreIterators, Builtins.Catch.finishWith, text, rebind]
        | some bytes =>
          by_cases bound : bytes.size ≤ sequenceSizeLimit <;>
            simp [mapFrame, restoreIterators, Builtins.Catch.finishWith, text, rebind, bound]
  · intro state
    cases ready : Builtins.Catch.unpack actual with
    | error => simp [Builtins.Catch.runWith, ready, finishState, SameScope]
    | ok fn =>
      rw [Builtins.Catch.runWith_retains observe callback actual state ready]
      exact (act fn).2 state

private theorem decorateAction (callback : Value → Meaning Value) (action : ∀ value, FrameAction (callback value))
    (items : List Value) : FrameAction (Iteration.decorate callback items) := by
  induction items with
  | nil => exact actionPure _
  | cons item rest ih =>
    rw [Iteration.decorate]
    exact actionBind (next := fun key => Iteration.decorate callback rest >>= fun pairs => pure ((item, key) :: pairs))
      (action item) fun key => actionBind ih fun pairs => actionPure ((item, key) :: pairs)

private theorem sortDecoratedAction (reverse : Bool) (pairs : List (Value × Value)) :
    FrameAction (Builtins.sortDecorated reverse pairs) := by
  constructor
  · intro s f
    simp only [Builtins.sortDecorated, rebind]
    split <;> rfl
  · intro s
    unfold Builtins.sortDecorated
    split <;> exact ⟨rfl, rfl⟩

private theorem keyedAction (callback : Value → Meaning Value) (action : ∀ value, FrameAction (callback value))
    (source : Value) (reverse : Bool) : FrameAction (Builtins.sortedKeyAt callback source reverse) := by
  let use (cursor : Cursor) := if cursor.remaining ≤ Builtins.sortedLimit then
    Builtins.sortedKeyItems callback reverse cursor.collect else throw (.sortedWorkLimit cursor.remaining)
  have uses (cursor : Cursor) : FrameAction (use cursor) := by
    unfold use
    split
    · exact actionBind (decorateAction callback action _) (sortDecoratedAction reverse)
    · exact actionThrow _
  cases setup : Builtins.sortRuneSource source <;> simp only [Builtins.sortedKeyAt, setup]
  · exact actionBind (next := fun (guard, cursor) state =>
      Iteration.restoreIterators state.iterators (use cursor (Iteration.enterIterator state guard)))
      (acquireAction source) (fun (guard, cursor) => scopedCursorAction (uses cursor) guard)
  · exact withSortRunesAction _ _ fun items =>
      actionBind (decorateAction callback action items) (sortDecoratedAction reverse)

private theorem builtinWithAction (program : Program) (available : List DeclarationId)
    (body : ClosureMeaning available) (id : Builtin) (args : Actual) :
    FrameAction (denoteBuiltinWith program available body id args) := by
  unfold denoteBuiltinWith
  split
  · exact catchAction program _ (fun fn => primitiveDispatchAction program available body fn ⟨[], []⟩) args
  cases Builtins.keyedSortArgs id args with
  | none =>
    cases Builtins.keyedExtremumArgs id args with
    | none => exact primitiveAction program id args
    | some params =>
      obtain ⟨kind, input, key⟩ := params
      exact extremumAction kind _ (unaryAction program available body key) input
  | some params =>
    obtain ⟨source, key, reverse⟩ := params
    exact keyedAction _ (unaryAction program available body key) source reverse

private theorem dispatch_scope {program : Program} {available : List DeclarationId}
    {s : State} {actual : Actual} {callee : Value} {out : Outcome Value}
    (h : Dispatches program available s callee actual out) : SameScope (finishState out) s := by
  have kept := prepare_scope program available actual callee s
  cases h with
  | reject rejected => simpa only [rejected, finishState] using kept
  | @builtin id bound next out prepared invoked =>
    rw [prepared] at kept
    have evaluated := builtin_eq (fun _ _ _ ran => (exec_iff_denoteBody ..).mp ran) invoked
    let body : ClosureMeaning available := fun plan => denoteBody program (withoutDeclaration available plan.id) plan.body
    have run := (builtinWithAction program available body id bound).2 next
    change denoteBuiltinWith program available body id bound next = out at evaluated
    rw [evaluated] at run
    exact ⟨run.1.trans kept.1, run.2.trans kept.2⟩
  | returned | failed => exact ⟨rfl, rfl⟩

theorem applies_scope {program : Program} {available : List DeclarationId} {shape : ArgumentShape}
    {s : State} {values : List Value} {out : Outcome Value}
    (h : Applies program available shape s values out) : SameScope (finishState out) s := by
  cases h with
  | @expansionError callee operands error next failed =>
    have same := expands_state failed
    change next = s at same
    subst next
    exact ⟨rfl, rfl⟩
  | expanded expanded dispatched =>
    have same := expands_state expanded
    change _ = s at same
    exact same ▸ dispatch_scope dispatched

@[expose] def commit (target : Binding) : Outcome Value → Outcome Flow
  | .ok value s => .ok .next (s.write target value)
  | .error error s => .error error s

private theorem dispatch_lower {program : Program} {available : List DeclarationId}
    {s t : State} {callee : Value} {actual : Actual} {out : Outcome Value}
    (h : Dispatches program available s callee actual out)
    (same : StateMatch 0 s t) (target : Binding) :
    (match prepareExpanded program available actual callee t with
    | .error error next => .error error next
    | .ok (.closure plan) next =>
      completeCall t (some target) (denoteBody program (withoutDeclaration available plan.id) plan.body next)
    | .ok (.builtin id actual) next =>
      Outcome.resume (denoteBuiltinWith program available (fun plan =>
        denoteBody program (withoutDeclaration available plan.id) plan.body) id actual next) (writeCallResult (some target))) =
      commit target (mapFrame (rebind · t.bindings) out) := by
  have prep := prepare_frame program available actual callee s t.bindings
  rw [same_rebound same] at prep
  rw [prep]
  cases h with
  | reject rejected => simp only [rejected, transportPlan, mapFrame, commit]
  | @builtin id bound next _ prepared invoked =>
    rw [prepared]
    simp only [transportPlan]
    have executed := builtin_eq (fun _ _ _ ran => (exec_iff_denoteBody ..).mp ran) invoked
    let body : ClosureMeaning available := fun plan => denoteBody program (withoutDeclaration available plan.id) plan.body
    have frame := (builtinWithAction program available body id bound).1 next t.bindings
    change denoteBuiltinWith program available body id bound next = out at executed
    change Outcome.resume (denoteBuiltinWith program available body id bound (rebind next t.bindings)) _ = _
    rw [frame, executed]
    cases out <;> rfl
  | @returned plan next final flow prepared ran =>
    rw [prepared]
    simp only [transportPlan, (exec_iff_denoteBody _ _ _ _ _).mp ran]
    cases flow <;>
      simp [completeCall, writeCallResult, commit, mapFrame, rebind, restoreCaller, ← same.slots, callValue]
  | failed prepared ran =>
    rw [prepared]
    simp only [transportPlan, (exec_iff_denoteBody _ _ _ _ _).mp ran]
    simp [completeCall, commit, mapFrame, rebind, restoreCaller, ← same.slots]

theorem lower_call {program : Program} {available : List DeclarationId} {shape : ArgumentShape}
    {s t : State} {values : List Value} {out : Outcome Value}
    (h : Applies program available shape s values out)
    (same : StateMatch 0 s t) (target : Binding)
    (callee : Languages.Starlark.Lists.Expr) (args : Arguments) (shapeEq : args.shape = shape)
    (readArgs : denote (Arguments.operands callee args) t = .ok values t) :
    denoteBody program available (.call (some target) callee args) t =
      commit target (mapFrame (rebind · t.bindings) out) := by
  rw [denoteBody, readArgs, Outcome.resume]
  cases h with
  | @expansionError callable operands error next failed =>
    have transported := frameRun (expand_frame (shape.collect operands)) same
    rw [expands_eq failed] at transported
    simp only [prepare, bind, EStateM.bind, Arguments.expand, shapeEq, transported, mapFrame, commit]
  | @expanded callable operands actual next out expanded dispatched =>
    have stopped := expands_state expanded
    change next = s at stopped
    subst next
    have transported := frameRun (expand_frame (shape.collect operands)) same
    rw [expands_eq expanded, mapFrame, same_rebound same] at transported
    simp only [prepare, bind, EStateM.bind, Arguments.expand, shapeEq, transported]
    exact dispatch_lower dispatched same target

end Silmaril.Proofs.Languages.Starlark.Functions.Lowering
