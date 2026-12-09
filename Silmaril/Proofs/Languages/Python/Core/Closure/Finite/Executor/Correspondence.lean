module

public import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs
import Silmaril.Languages.Python.Core.Closure.Executor.Thms
import Silmaril.Languages.Python.Core.Closure.Try.Thms
import Silmaril.Languages.Python.Core.Closure.Try.Finally.Thms
import Silmaril.Languages.Python.Core.Closure.Thms
import Silmaril.Languages.Python.Core.Closure.Finite.Dispatch.Thms
import Silmaril.Languages.Python.Core.Closure.Finite.Thms
import Silmaril.Semantics.Operational.Projection.Thms
import Silmaril.Languages.Python.Core.Closure.Generator.Thms

public section

namespace Silmaril.Proofs.Languages.Python.Core.Closure.Finite.Executor

open Silmaril.Languages.Python
open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Core.Closure.Finite
open Silmaril.Languages.Python.Core.Closure.Finite.Executor
open Silmaril.Languages.Python.Core.Closure.Executor
  (CodeTable Continuation Event GlobalLookup MetadataFailure MetadataField Stack Operand NameRead PreparedArgument Preparation LocalModuleRead loadedLocalModule? coldLoad
    evalCallIn evalCallWith evalPreparedCall evalPreparedWith evalTupleLen prepareArguments prepareCall invokePrepared withHeap readHeap
    callLinkedClass prepareLinkedClass initializerCaller prepareIntNew intNewCaller finishIntNew
    evalClassPartWith expandClassStar evalClassWith afterClass evalFixedClassWith afterFixedClass
    evalMutationWith commitMutationWith afterMutation applyHeapUpdateWith dictionaryWith readDictionaryWith
    prepareDictionaryLoopItem applyDictionaryLoopItem
    preparedClassBodyInputs finishPreparedClassBody evalPreparedClassBody
    linkedHasattrOperands? linkedHasattrWith applyIteratorAction prepareLinkedIteration finishIterationStep
    invokeImmediate invokeClassMethodGet invokeStockExec invokeStockExecWith stockExecTarget
    prepareExecNamespace executeStockExecText runExecStatements prepareExecStatement checkExecSource ExecNamespace
    allocateReference createClosureWith applyDictionaryDisplay prepareDictionaryView invokeDictionaryView applyStockSet prepareStockSet invokeStockSet
    allocateFlatList applyFlatList invokeStockList invokeStockDict clearBoundDictionary prepareBoundDictionaryClear updateBoundDictionary prepareBoundDictionaryUpdate updateDictionaryPairs prepareDictionaryPair invokeBoundDictionary settleNativeExpectation
    performGenerator prepareGeneratorAppend prepareGeneratorRange storeGeneratorOutcome finishFunctionGenerator
    generatorFault resumeFunctionGenerator createFunctionGenerator advanceIteratorWith withHeap
    expectNativeException invokeStockRangeWith allocatePreparedRange prepareStockRange prepareRangeStop NameRead StockTypeCall ExplicitTypeNew checkFlatListMethodReceiver prepareFlatListCall commitFlatListCall
    readListSliceOperand evalListSliceChain
    allocateTrackedTuple evalAugmentWith evalTrackedTupleWith prepareAugment AugmentResult
    allocateListMembers applyListDisplay evalNestedListDisplayWith evalListDisplayItemWith prepareListMember)
open Silmaril.Languages.Python.Core.Closure.Executor renaming advanceWith → coreAdvanceWith, advanceIn → coreAdvance,
  fail → coreFail, failDispatch → coreFailDispatch, failMetadata → coreFailMetadata, resumeStore → coreResumeStore,
  enter → coreEnter, runPrefixIn → coreRunPrefix, runPrefixWith → coreRunPrefixWith, stepIn_iff → coreStepIff,
  callStockObject → coreCallStockObject, invokeNative → coreInvokeNative, receiveInitializer → coreReceiveInitializer,
  receiveIntNew → coreReceiveIntNew, invoke → coreInvoke, receive → coreReceive,
  afterTry → coreAfterTry, tryOperations → coreTryOperations, finallyStep → coreFinallyStep,
  State → CoreState, Body → CoreBody
open Semantics.Operational

private theorem fail_project (heap : HeapTable) (stack : Stack) (error : Failure) :
    (fail heap stack error).project = coreFail heap.project stack error := by
  cases error <;> rfl

private theorem failDispatch_project (heap : HeapTable) (stack : Stack)
    (error : Silmaril.Languages.Python.Core.Closure.Dispatch.Failure) :
    (failDispatch heap stack error).project = coreFailDispatch heap.project stack error := by
  cases error with
  | call failure => exact fail_project heap stack failure
  | missingCode key => rfl
  | layoutMismatch expected actual => rfl

private theorem failMetadata_project (field : MetadataField) (heap : HeapTable) (stack : Stack)
    (error : MetadataFailure) :
    (failMetadata field heap stack error).project = coreFailMetadata field heap.project stack error := by
  cases error with
  | read failure => exact fail_project heap stack failure
  | code failure => exact failDispatch_project heap stack failure
  | unprofiled ref => rfl
  | wrongCodeNamesProfile ref actual => rfl
  | nonFunction => rfl

private theorem resumeStore_project {layout : Layout} (source : Snapshot layout) (destination : Slot layout)
    (value : Value) (body : CoreBody layout) (stack : Stack) :
    (resumeStore source destination value body stack).project =
      coreResumeStore source.heap.project source.frame destination value body stack := by
  unfold resumeStore coreResumeStore
  rw [← source.write_project destination value]
  cases source.write destination value with
  | error failure => exact fail_project source.heap stack failure
  | ok updated => rfl

private theorem allocate_project (table : HeapTable) (value : Value) :
    (preparation.allocate table value).project = Preparation.ordinary.allocate table.project value := by
  have projected := HeapTable.write_project (table.reserve 1) ⟨table.next⟩ value
  rw [HeapTable.reserve_project] at projected
  have wrote : (table.project.reserve 1).write ⟨table.next⟩ value =
      some (table.project.allocate value).2 := Heap.allocate_write table.project value
  rw [wrote] at projected
  simpa [HeapTable.write, HeapTable.reserve, Nat.lt_succ_self, preparation, Preparation.ordinary] using projected

private theorem dictionary_heap_project (table : HeapTable) (display : List Core.Module.Dictionary.Entry) :
    let data := Value.dictionaryData (Core.Module.Dictionary.build display)
    ((table.reserve 1).bind ⟨table.next⟩ data (Nat.lt_succ_self table.next)).project =
      (table.project.materializeDictionary display).2 :=
  allocate_project table _

private theorem prepareLinkedClass_project (heap : HeapTable) (definition : LinkedClass) (arity : Nat)
    (enterInitializer : Bool) :
    Try.mapReached HeapTable.project (prepareLinkedClass preparation heap definition arity enterInitializer) =
      prepareLinkedClass Preparation.ordinary heap.project definition arity enterInitializer := by
  have heapProjection : preparation.project heap = heap.project := rfl
  have idProjection : Preparation.ordinary.project heap.project = heap.project := rfl
  cases layout : definition.emptyStrProfile <;> cases arity <;>
    cases resolved : Class.initializer heap.project definition with
    | error => simp [prepareLinkedClass, layout, heapProjection, idProjection, resolved, Try.mapReached]
    | ok init =>
      cases init <;> cases enterInitializer <;>
        simp [prepareLinkedClass, layout, heapProjection, idProjection, resolved, Try.mapReached, allocate_project]

private theorem linkedClass_project (heap : HeapTable) (definition : LinkedClass) (arity : Nat) :
    Try.mapReached HeapTable.project (callLinkedClass preparation heap definition arity) =
      callLinkedClass Preparation.ordinary heap.project definition arity := by
  simp only [callLinkedClass, ← prepareLinkedClass_project]
  cases prepareLinkedClass preparation heap definition arity false <;> rfl

private theorem stockObject_project (heap : HeapTable) (arity : Nat) :
    Try.mapReached HeapTable.project (preparation.callStockObject heap arity) =
      Preparation.ordinary.callStockObject heap.project arity := by
  cases arity with
  | succ _ => rfl
  | zero =>
    let value := Value.stockObject ⟨heap.next⟩
    have projected := HeapTable.write_project (heap.reserve 1) ⟨heap.next⟩ value
    rw [HeapTable.reserve_project] at projected
    have same : (heap.project.reserve 1).write ⟨heap.next⟩ value =
        some (heap.project.materializeStockObject).2 := Heap.allocate_write heap.project value
    rw [same] at projected
    have heaps : ((heap.reserve 1).bind ⟨heap.next⟩ value (Nat.lt_succ_self heap.next)).project =
        (heap.project.materializeStockObject).2 := by
      simpa [HeapTable.write, HeapTable.reserve, Nat.lt_succ_self] using projected
    change EStateM.Result.ok value _ = EStateM.Result.ok value (heap.project.materializeStockObject).2
    rw [heaps]

private theorem callStockObject_project (heap : HeapTable) (caller : Call.Saved Continuation)
    (stack : Stack) (arity : Nat) :
    (callStockObject heap caller stack arity).project = coreCallStockObject heap.project caller stack arity := by
  rw [callStockObject, coreCallStockObject, ← stockObject_project]
  cases preparation.callStockObject heap arity with
  | ok => rfl
  | error error reached => exact fail_project reached stack error

private theorem withHeap_project {α : Type} (heap : HeapTable) (result : Except Failure α) :
    Try.mapReached HeapTable.project (withHeap heap result) = withHeap heap.project result := by
  cases result <;> rfl

private theorem applyHeapUpdateWith_project (heap : HeapTable) (update : Class.HeapUpdate) :
    Try.mapReached HeapTable.project (applyHeapUpdateWith preparation heap update) =
      applyHeapUpdateWith Preparation.ordinary heap.project update := by
  simp only [applyHeapUpdateWith, preparation, Preparation.ordinary]
  rw [← HeapTable.write_project]
  cases heap.write update.cell update.value with
  | none => rfl
  | some reached =>
    cases update.append with
    | none => rfl
    | some value => exact congrArg (EStateM.Result.ok (ε := Failure) ()) (allocate_project reached value)

private theorem finishPreparedClassBody_project (heap : HeapTable) (object : Core.Module.Dictionary.Object)
    (before after : Class.Prepared.Entries) (result : Except Failure Unit) :
    Try.mapReached HeapTable.project (finishPreparedClassBody preparation heap object before after result) =
      finishPreparedClassBody Preparation.ordinary heap.project object before after result := by
  unfold finishPreparedClassBody
  split
  · exact withHeap_project heap _
  · rw [← applyHeapUpdateWith_project]
    cases applyHeapUpdateWith preparation heap ⟨⟨object.address⟩, namespaceDictionaryData after, none⟩ with
    | error => rfl
    | ok _ reached => exact withHeap_project reached _

private theorem evalPreparedClassBody_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (heap : HeapTable) (receiver : NameRead layout) (plan : Class.Prepared.Plan) :
    Try.mapReached HeapTable.project (evalPreparedClassBody preparation globals frame heap receiver plan) =
      evalPreparedClassBody Preparation.ordinary globals frame heap.project receiver plan := by
  simp only [evalPreparedClassBody, show preparation.project heap = heap.project from rfl,
    show Preparation.ordinary.project heap.project = heap.project from rfl]
  split
  · rfl
  · split <;> exact finishPreparedClassBody_project heap _ _ _ _

private theorem dictionaryWith_project (heap : HeapTable) (receiver : Value) :
    Try.mapReached HeapTable.project (dictionaryWith preparation heap receiver) =
      dictionaryWith Preparation.ordinary heap.project receiver := by
  have finiteHeap : preparation.project heap = heap.project := rfl
  have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
  simp only [dictionaryWith, finiteHeap, ordinaryHeap]
  cases access : Class.instanceDictionary heap.project receiver with
  | error => rfl
  | ok result =>
    cases result with
    | existing => rfl
    | materialize instanceValue =>
      simp only []
      rw [← applyHeapUpdateWith_project]
      cases applyHeapUpdateWith preparation heap (Class.materializeDictionary heap.project instanceValue []).2 <;> rfl

private theorem readDictionaryWith_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (receiver : NameRead layout) (heap : HeapTable) :
    Try.mapReached HeapTable.project (readDictionaryWith preparation globals frame receiver heap) =
      readDictionaryWith Preparation.ordinary globals frame receiver heap.project := by
  have finiteHeap : preparation.project heap = heap.project := rfl
  have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
  simp only [readDictionaryWith, finiteHeap, ordinaryHeap]
  cases receiver.evalIn globals heap.project frame with
  | error => rfl
  | ok value => exact dictionaryWith_project heap value

private theorem linkedHasattrWith_project (heap : HeapTable) (instanceValue : LinkedInstance) (name : Core.Text) :
    Try.mapReached HeapTable.project (linkedHasattrWith preparation heap instanceValue name) =
      linkedHasattrWith Preparation.ordinary heap.project instanceValue name := by
  simp only [linkedHasattrWith]
  split
  · rw [← dictionaryWith_project]
    cases dictionaryWith preparation heap (.linkedInstance instanceValue) <;> rfl
  · split <;> exact withHeap_project heap _

private theorem applyIteratorAction_project (heap : HeapTable) (action : Except Failure Iterator.Action) :
    Try.mapReached HeapTable.project (applyIteratorAction preparation heap action) =
      applyIteratorAction Preparation.ordinary heap.project action := by
  cases action with
  | error => rfl
  | ok action =>
    cases action with
    | reuse => rfl
    | allocate items =>
      exact congrArg (EStateM.Result.ok (ε := Failure) (Value.tupleIterator ⟨heap.next⟩))
        (allocate_project heap (.tupleIteratorData items))
    | advance identity first rest =>
      simp only [applyIteratorAction, preparation, Preparation.ordinary]
      rw [← HeapTable.write_project]
      cases heap.write identity (.tupleIteratorData rest) <;> rfl
    | reuseList => rfl
    | allocateList receiver =>
      exact congrArg (EStateM.Result.ok (ε := Failure) (Value.listIterator ⟨heap.next⟩))
        (allocate_project heap (.listIteratorData (.active receiver 0)))
    | advanceList identity cursor item =>
      simp only [applyIteratorAction, preparation, Preparation.ordinary]
      rw [← HeapTable.write_project]
      cases heap.write identity (.listIteratorData cursor) <;> cases item <;> rfl
    | reuseRange => rfl
    | allocateRange cursor =>
      exact congrArg (EStateM.Result.ok (ε := Failure) (Value.rangeRef .iterator ⟨heap.next⟩))
        (allocate_project heap (.rangeState .iterator cursor))
    | advanceRange identity item cursor =>
      simp only [applyIteratorAction, preparation, Preparation.ordinary]
      rw [← HeapTable.write_project]
      cases heap.write identity (.rangeState .iterator cursor) <;> rfl
    | reuseLive => rfl
    | allocateLive cursor =>
      exact congrArg (EStateM.Result.ok (ε := Failure) (Value.liveIterator ⟨heap.next⟩))
        (allocate_project heap (.liveIteratorData cursor))
    | advanceLive identity cursor item =>
      simp only [applyIteratorAction, preparation, Preparation.ordinary]
      rw [← HeapTable.write_project]
      cases heap.write identity (.liveIteratorData cursor) <;> cases item <;> rfl
    | failLive identity cursor error =>
      simp only [applyIteratorAction, preparation, Preparation.ordinary]
      rw [← HeapTable.write_project]
      cases heap.write identity (.liveIteratorData cursor) <;> rfl
    | allocateRangeGenerator cursor =>
      let source := Value.rangeState .iterator cursor
      let data := Value.liveIteratorData (.rangeGenerator ⟨heap.next⟩ none)
      let acquired := preparation.allocate heap source
      let ordinary := Preparation.ordinary.allocate heap.project source
      change EStateM.Result.ok (ε := Failure) (Value.liveIterator ⟨acquired.project.next⟩)
          (preparation.allocate acquired data).project =
        EStateM.Result.ok (ε := Failure) (Value.liveIterator ⟨ordinary.next⟩) (Preparation.ordinary.allocate ordinary data)
      simp only [acquired, ordinary, allocate_project]
    | yieldRangeGenerator generator iterator next value =>
      simp only [applyIteratorAction, preparation, Preparation.ordinary]
      rw [← HeapTable.write_project]
      cases stored : heap.write iterator (.rangeState .iterator next) with
      | none => rfl
      | some reached =>
        simp only [Option.map_some]
        rw [← HeapTable.write_project]
        cases reached.write generator (.liveIteratorData (.rangeGenerator iterator (some value))) <;> rfl

private theorem clearBoundDictionary_project (heap : HeapTable) (object : Core.Module.Dictionary.Object) (arity : Nat) :
    Try.mapReached HeapTable.project (clearBoundDictionary preparation heap object arity) =
      clearBoundDictionary Preparation.ordinary heap.project object arity := by
  have finiteHeap : preparation.project heap = heap.project := rfl
  have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
  simp only [clearBoundDictionary, finiteHeap, ordinaryHeap]
  cases prepareBoundDictionaryClear heap.project object arity with
  | error => rfl
  | ok update =>
    simp only []
    rw [← applyHeapUpdateWith_project]
    cases applyHeapUpdateWith preparation heap update <;> rfl

private theorem updateDictionaryPairs_project (object : Core.Module.Dictionary.Object) (index : Nat)
    (items : List (Core.Module.Dictionary.UpdateItem Core.Module.Dictionary.Atom)) (heap : HeapTable) :
    Try.mapReached HeapTable.project (updateDictionaryPairs preparation object index items heap) =
      updateDictionaryPairs Preparation.ordinary object index items heap.project := by
  induction items generalizing index heap with
  | nil => rfl
  | cons item rest ih =>
    have finiteHeap : preparation.project heap = heap.project := rfl
    have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
    simp only [updateDictionaryPairs, finiteHeap, ordinaryHeap]
    cases prepareDictionaryPair heap.project object index item with
    | error => rfl
    | ok change =>
      simp only []
      rw [← applyHeapUpdateWith_project]
      cases applyHeapUpdateWith preparation heap change with
      | error => rfl
      | ok _ reached => exact ih (index + 1) reached

private theorem updateBoundDictionary_project (heap : HeapTable) (object : Core.Module.Dictionary.Object)
    (arguments : List Value) :
    Try.mapReached HeapTable.project (updateBoundDictionary preparation heap some object arguments) =
      updateBoundDictionary Preparation.ordinary heap.project some object arguments := by
  have finiteHeap : preparation.project heap = heap.project := rfl
  have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
  simp only [updateBoundDictionary, finiteHeap, ordinaryHeap]
  cases prepareBoundDictionaryUpdate some heap.project object arguments with
  | error => rfl
  | ok update =>
    cases update with
    | unchanged => rfl
    | pairs items => exact updateDictionaryPairs_project object 0 items heap
    | merge change =>
      simp only []
      rw [← applyHeapUpdateWith_project]
      cases applyHeapUpdateWith preparation heap change <;> rfl

private theorem allocateReference_project (heap : HeapTable)
    (reference : CellId → Value) (data : Value) :
    Try.mapReached HeapTable.project (allocateReference preparation heap reference data) =
      allocateReference Preparation.ordinary heap.project reference data :=
  congrArg (EStateM.Result.ok (ε := Failure) (reference ⟨heap.next⟩)) (allocate_project heap data)

private theorem invokeDictionaryView_project (heap : HeapTable)
    (kind : Core.Module.Dictionary.ViewKind) (object : Core.Module.Dictionary.Object) (arity : Nat) :
    Try.mapReached HeapTable.project (invokeDictionaryView preparation heap kind object arity) =
      invokeDictionaryView Preparation.ordinary heap.project kind object arity := by
  have finiteHeap : preparation.project heap = heap.project := rfl
  have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
  simp only [invokeDictionaryView, finiteHeap, ordinaryHeap]
  cases prepareDictionaryView heap.project kind object arity with
  | error => rfl
  | ok => exact allocateReference_project heap _ _

private theorem applyStockSet_project (heap : HeapTable)
    (prepared : Except Failure (List Core.Module.StockSet.Member)) :
    Try.mapReached HeapTable.project (applyStockSet preparation heap prepared) =
      applyStockSet Preparation.ordinary heap.project prepared := by
  cases prepared with
  | error => rfl
  | ok => exact allocateReference_project heap _ _

private theorem applyDictionaryDisplay_project (heap : HeapTable)
    (prepared : Except Failure (List Core.Module.Dictionary.Entry)) :
    Try.mapReached HeapTable.project (applyDictionaryDisplay preparation heap prepared) =
      applyDictionaryDisplay Preparation.ordinary heap.project prepared := by
  cases prepared with
  | error => rfl
  | ok => simpa only [applyDictionaryDisplay] using allocateReference_project heap _ _

private theorem invokeBoundDictionary_project (heap : HeapTable) (method : Core.Module.Dictionary.Method)
    (object : Core.Module.Dictionary.Object) (arguments : List Value) :
    Try.mapReached HeapTable.project (invokeBoundDictionary preparation heap some method object arguments) =
      invokeBoundDictionary Preparation.ordinary heap.project some method object arguments := by
  cases method with
  | clear => exact clearBoundDictionary_project heap object _
  | update => exact updateBoundDictionary_project heap object arguments
  | keys => exact invokeDictionaryView_project heap .keys object _
  | values => exact invokeDictionaryView_project heap .values object _
  | items => exact invokeDictionaryView_project heap .items object _
  | get | getItem | contains => exact withHeap_project heap _

private theorem settleNativeExpectation_project {α : Type} (expected : List ExceptionClass) (onReturn : Option String)
    (result : EStateM.Result Failure HeapTable α) :
    Try.mapReached HeapTable.project (settleNativeExpectation expected onReturn result) =
      settleNativeExpectation expected onReturn (Try.mapReached HeapTable.project result) := by
  cases result with
  | ok => rfl
  | error failure reached =>
    cases failure with
    | defined error =>
      by_cases accepted : (matchingExceptionClass expected error.classify).isSome
      · simp only [settleNativeExpectation, ite_eq_left accepted, Try.mapReached]
      · simp only [settleNativeExpectation, ite_eq_right accepted, Try.mapReached]
    | _ => rfl

private theorem stockTypeConstructor_project (heap : HeapTable) (callee : Value)
    (input : StockTypeCall.Inputs) (space : Value) :
    Try.mapReached HeapTable.project (StockTypeCall.runConstructor preparation heap callee input space) =
      StockTypeCall.runConstructor Preparation.ordinary heap.project callee input space := by
  simp only [StockTypeCall.runConstructor, preparation, Preparation.ordinary, id_eq]
  split
  · rfl
  · exact congrArg (EStateM.Result.ok (ε := Failure) _) (allocate_project heap _)

private theorem stockTypeDispatch_project (heap : HeapTable) (input : StockTypeCall.Inputs) (space : Value) :
    Try.mapReached HeapTable.project (StockTypeCall.dispatch preparation heap input space) =
      StockTypeCall.dispatch Preparation.ordinary heap.project input space := by
  unfold StockTypeCall.dispatch
  split
  · exact stockTypeConstructor_project heap _ _ _
  · split
    · rw [settleNativeExpectation_project, stockTypeConstructor_project]
    · rfl
    · rfl

private theorem explicitTypeNew_project {layout : Layout} (globals : GlobalLookup) (heap : HeapTable)
    (frame : Frame layout) (call : ExplicitTypeNew layout) :
    Try.mapReached HeapTable.project (call.evalWith preparation globals frame heap) =
      call.evalWith Preparation.ordinary globals frame heap.project := by
  simp only [ExplicitTypeNew.evalWith, preparation, Preparation.ordinary, id_eq]
  split
  · rfl
  · exact congrArg (EStateM.Result.ok (ε := Failure) _) (allocate_project heap _)

private theorem stockTypeCall_project {layout : Layout} (globals : GlobalLookup) (heap : HeapTable)
    (frame : Frame layout) (call : StockTypeCall layout) :
    Try.mapReached HeapTable.project (call.evalWith preparation globals frame heap) =
      call.evalWith Preparation.ordinary globals frame heap.project := by
  simp only [StockTypeCall.evalWith, show preparation.project heap = heap.project from rfl,
    show Preparation.ordinary.project heap.project = heap.project from rfl]
  split
  · rfl
  · split
    · exact stockTypeDispatch_project heap _ _
    · rw [stockTypeDispatch_project, allocate_project]

private theorem performGenerator_project (globals : GlobalLookup) (table : CodeTable)
    (heap : HeapTable) (request : Generator.Request) :
    Try.mapReached HeapTable.project (performGenerator preparation globals table heap request) =
      performGenerator Preparation.ordinary globals table heap.project request := by
  cases request with
  | assertEqual => exact withHeap_project heap _
  | rejectCall => rfl
  | emptyList =>
    exact congrArg (EStateM.Result.ok (ε := Failure) (Generator.Reply.value (.list heap.next)))
      (allocate_project heap (.flatList ⟨heap.next, []⟩))
  | append address value =>
    have finiteHeap : preparation.project heap = heap.project := rfl
    have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
    simp only [performGenerator, finiteHeap, ordinaryHeap]
    cases prepareGeneratorAppend heap.project address value with
    | error => rfl
    | ok content =>
      simp only [preparation, Preparation.ordinary]
      rw [← HeapTable.write_project]
      cases heap.write ⟨address⟩ content <;> rfl
  | acquireRange args frame =>
    have finiteHeap : preparation.project heap = heap.project := rfl
    have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
    simp only [performGenerator, finiteHeap, ordinaryHeap]
    cases prepareGeneratorRange globals heap.project frame args with
    | error => rfl
    | ok range =>
      let cursor : Iterator.RangeCursor := ⟨range.start, range.stop, range.step⟩
      let first := preparation.allocate heap (.rangeState .value cursor)
      let ordinary := Preparation.ordinary.allocate heap.project (.rangeState .value cursor)
      change EStateM.Result.ok (ε := Failure) (Generator.Reply.cursor first.project.next)
          (preparation.allocate first (.rangeState .iterator cursor)).project =
        EStateM.Result.ok (ε := Failure) (Generator.Reply.cursor ordinary.next)
          (Preparation.ordinary.allocate ordinary (.rangeState .iterator cursor))
      simp only [first, ordinary, allocate_project]
  | pull address =>
    have finiteHeap : preparation.project heap = heap.project := rfl
    have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
    simp only [performGenerator, finiteHeap, ordinaryHeap]
    cases Iterator.rangeCursor? heap.project .iterator ⟨address⟩ with
    | none => rfl
    | some cursor =>
      cases step : cursor.advance with
      | none => simp only [step, Try.mapReached]
      | some result =>
        rcases result with ⟨value, next⟩
        simp only [step, preparation, Preparation.ordinary]
        rw [← HeapTable.write_project]
        cases heap.write ⟨address⟩ (.rangeState .iterator next) <;> rfl

private theorem storeGeneratorOutcome_project (heap : HeapTable) (id : CellId)
    (cursor : LiveIteratorCursor) (result : Except Failure Value) :
    Try.mapReached HeapTable.project (storeGeneratorOutcome preparation heap id cursor result) =
      storeGeneratorOutcome Preparation.ordinary heap.project id cursor result := by
  simp only [storeGeneratorOutcome, preparation, Preparation.ordinary]
  rw [← HeapTable.write_project]
  cases heap.write id (.liveIteratorData cursor) <;> cases result <;> rfl

private theorem resumeFunctionGenerator_project (globals : GlobalLookup) (heap : HeapTable)
    (id : CellId) (frame : Generator.Frame) (table : CodeTable) :
    Try.mapReached HeapTable.project (resumeFunctionGenerator preparation globals heap id frame table) =
      resumeFunctionGenerator Preparation.ordinary globals heap.project id frame table := by
  unfold resumeFunctionGenerator
  cases frame.resumeNext with
  | error => exact storeGeneratorOutcome_project heap id _ _
  | ok ready =>
    dsimp only
    have agrees (source : HeapTable) (request : Generator.Request) :
        Generator.projectReply HeapTable.project (performGenerator preparation globals table source request) =
          performGenerator Preparation.ordinary globals table source.project request := by
      have aligned := performGenerator_project globals table source request
      cases h : performGenerator preparation globals table source request <;>
        simpa only [h, Try.mapReached, Generator.projectReply] using aligned
    rw [← Generator.run_project HeapTable.project (performGenerator preparation globals table)
      (performGenerator Preparation.ordinary globals table) agrees 128 ready heap]
    cases Generator.run (performGenerator preparation globals table) 128 ready heap with
    | mk outcome reached => cases outcome <;> exact storeGeneratorOutcome_project reached id _ _

private theorem advanceIteratorWith_project (globals : GlobalLookup) (heap : HeapTable) (iterator : Value)
    (table : CodeTable := fun _ => none) :
    Try.mapReached HeapTable.project (advanceIteratorWith preparation globals heap iterator table) =
      advanceIteratorWith Preparation.ordinary globals heap.project iterator table := by
  cases iterator <;> try (simp only [advanceIteratorWith]; exact applyIteratorAction_project heap _)
  case liveIterator id =>
    have finiteHeap : preparation.project heap = heap.project := rfl
    have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
    simp only [advanceIteratorWith, finiteHeap, ordinaryHeap]
    cases Iterator.liveCursor? heap.project id with
    | none => exact applyIteratorAction_project heap _
    | some cursor =>
      cases cursor <;> first | exact resumeFunctionGenerator_project globals heap id _ table | exact applyIteratorAction_project heap _

private theorem expectNativeException_project (heap : HeapTable) (onReturn : Option String) (arguments : List Value)
    (globals : GlobalLookup) (table : CodeTable) :
    Try.mapReached HeapTable.project (expectNativeException preparation heap onReturn arguments globals table) =
      expectNativeException Preparation.ordinary heap.project onReturn arguments globals table := by
  cases arguments with
  | nil => rfl
  | cons expected rest =>
    cases rest with
    | nil => rfl
    | cons callback arguments =>
      cases callback <;> try rfl
      case boundDictionary method object =>
        cases selected : expected.exceptionTargets? with
        | none => simp only [expectNativeException, selected, Try.mapReached]
        | some classes =>
          simp only [expectNativeException, selected, settleNativeExpectation_project,
            invokeBoundDictionary_project]

      case stockIterator operation =>
        cases operation <;> try rfl
        case next =>
          cases arguments with
          | nil => rfl
          | cons first rest =>
            cases rest with
            | cons => cases first <;> rfl
            | nil =>
              cases first <;> try rfl
              case liveIterator id =>
                have finiteHeap : preparation.project heap = heap.project := rfl
                have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
                simp only [expectNativeException, finiteHeap, ordinaryHeap]
                cases expected.exceptionTargets? with
                | none => rfl
                | some classes =>
                  cases Iterator.liveCursor? heap.project id with
                  | none => rfl
                  | some cursor =>
                    cases cursor <;> try rfl
                    all_goals simp only [settleNativeExpectation_project, advanceIteratorWith_project]
      case stockBuiltin builtin =>
        cases builtin <;> try rfl
        case range =>
          cases selected : expected.exceptionTargets? with
          | none => simp only [expectNativeException, selected, Try.mapReached]
          | some classes =>
            simp only [expectNativeException, selected, settleNativeExpectation_project,
              withHeap_project]
            rfl

private theorem applyFlatList_project (heap : HeapTable)
    (contents : Except Failure (List Core.Module.TupleDispatch.Element)) :
    Try.mapReached HeapTable.project (applyFlatList preparation heap contents) =
      applyFlatList Preparation.ordinary heap.project contents := by
  cases contents with
  | error => rfl
  | ok contents =>
    exact congrArg (EStateM.Result.ok (ε := Failure) (Value.flatList ⟨heap.next, contents⟩))
      (allocate_project heap (.flatList ⟨heap.next, contents⟩))

private theorem readListSliceOperand_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (operand : ListSlice.Input) (heap : HeapTable) :
    Try.mapReached HeapTable.project (readListSliceOperand preparation globals frame operand heap) =
      readListSliceOperand Preparation.ordinary globals frame operand heap.project := by
  cases operand with
  | global name => exact withHeap_project heap _
  | display items => exact applyFlatList_project heap (.ok items)
  | slice name bounds => exact applyFlatList_project heap _

private theorem listSliceCompare_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (left : Value) (rest : List ListSlice.Input) (heap : HeapTable) :
    Try.mapReached HeapTable.project (ListSlice.compareFrom
      (readListSliceOperand preparation globals frame) (ListSlice.equal ∘ HeapTable.project) left rest heap) =
      ListSlice.compareFrom (readListSliceOperand Preparation.ordinary globals frame) ListSlice.equal
        left rest heap.project := by
  induction rest generalizing heap left with
  | nil => rfl
  | cons next rest ih =>
    simp only [ListSlice.compareFrom, ← readListSliceOperand_project]
    cases readListSliceOperand preparation globals frame next heap with
    | error => rfl
    | ok right reached =>
      simp only [Try.mapReached, Function.comp_apply]
      cases ListSlice.equal reached.project left right with
      | error => rfl
      | ok same => cases same with
        | false => rfl
        | true => exact ih right reached

theorem listSliceChain_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (plan : ListSlice.Chain) (heap : HeapTable) :
    Try.mapReached HeapTable.project (evalListSliceChain preparation globals frame plan heap) =
      evalListSliceChain Preparation.ordinary globals frame plan heap.project := by
  simp only [evalListSliceChain, ← readListSliceOperand_project]
  cases readListSliceOperand preparation globals frame plan.first heap with
  | error => rfl
  | ok value reached => exact listSliceCompare_project globals frame value (plan.second :: plan.rest) reached

private theorem invokeStockDict_project (heap : HeapTable) (arguments : List Value) :
    Try.mapReached HeapTable.project (invokeStockDict preparation heap some arguments) =
      invokeStockDict Preparation.ordinary heap.project some arguments := by
  rcases arguments with _ | ⟨value, _ | _⟩
  · rfl
  · cases value <;> try rfl
    case dictionary object =>
      have finiteHeap : preparation.project heap = heap.project := rfl
      have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
      cases found : heap.project.dictionaryEntries? object with
      | none => simp [invokeStockDict, finiteHeap, ordinaryHeap, found, Try.mapReached]
      | some entries =>
        simp only [invokeStockDict, finiteHeap, ordinaryHeap, found]
        exact congrArg (EStateM.Result.ok (ε := Failure) (Value.dictionary ⟨heap.next⟩))
          (allocate_project heap (.dictionaryData entries))
  · rfl

private theorem runExecStatements_project (heap : HeapTable) (object : Core.Module.Dictionary.Object)
    (builtins : Option Core.Module.Dictionary.Object) (statements : List Core.ExecText.Statement) :
    Try.mapReached HeapTable.project (runExecStatements preparation object builtins statements heap) =
      runExecStatements Preparation.ordinary object builtins statements heap.project := by
  induction statements generalizing heap with
  | nil => rfl
  | cons statement rest ih =>
    have finiteHeap : preparation.project heap = heap.project := rfl
    have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
    simp only [runExecStatements, finiteHeap, ordinaryHeap]
    cases prepareExecStatement heap.project object builtins statement with
    | error => rfl
    | ok update =>
      cases update with
      | none => exact ih heap
      | some update =>
        simp only []
        rw [← applyHeapUpdateWith_project]
        cases applyHeapUpdateWith preparation heap update with
        | error => rfl
        | ok _ reached => exact ih reached

private theorem executeStockExecText_project (heap : HeapTable) (object : Core.Module.Dictionary.Object)
    (target : ExecNamespace) (source : Option Value) :
    Try.mapReached HeapTable.project (executeStockExecText preparation heap object target source) =
      executeStockExecText Preparation.ordinary heap.project object target source := by
  cases checked : checkExecSource source with
  | error => simp [executeStockExecText, checked, Try.mapReached]
  | ok statements =>
    simpa only [executeStockExecText, checked] using runExecStatements_project heap object target.builtins statements

theorem invokeStockExecWith_project (heap : HeapTable) (callerBuiltins : Option Core.Module.Dictionary.Object)
    (arguments : List Value) :
    Try.mapReached HeapTable.project (invokeStockExecWith preparation heap callerBuiltins some arguments) =
      invokeStockExecWith Preparation.ordinary heap.project callerBuiltins some arguments := by
  have finiteHeap : preparation.project heap = heap.project := rfl
  have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
  simp only [invokeStockExecWith, finiteHeap, ordinaryHeap]
  rcases stockExecTarget heap.project some arguments with failure | ⟨input, object⟩
  · rfl
  · simp only []
    cases prepareExecNamespace heap.project callerBuiltins object with
    | error failure => rfl
    | ok target =>
      simp only []
      cases target.insertion with
      | none => exact executeStockExecText_project heap object target (some input)
      | some update =>
        simp only []
        rw [← applyHeapUpdateWith_project]
        cases applyHeapUpdateWith preparation heap update with
        | error => rfl
        | ok _ reached => exact executeStockExecText_project reached object target (some input)

private theorem invokeImmediate_project (heap : HeapTable) (arguments : List Value) (native : NativeCallable)
    (globals : GlobalLookup) (table : CodeTable := fun _ => none) :
    Try.mapReached HeapTable.project (invokeImmediate preparation heap arguments native globals table) =
      invokeImmediate Preparation.ordinary heap.project arguments native globals table := by
  cases native with
  | generatorFunction code =>
    simp only [invokeImmediate, createFunctionGenerator]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact allocateReference_project heap _ _
  | stockHasattr =>
    simp only [invokeImmediate]
    cases linkedHasattrOperands? arguments with
    | none => exact withHeap_project heap _
    | some operands =>
      obtain ⟨instanceValue, name⟩ := operands
      exact linkedHasattrWith_project heap instanceValue name
  | stockBuiltin builtin =>
    cases builtin with
    | cellType =>
      cases arguments with
      | nil =>
        exact congrArg (EStateM.Result.ok (ε := Failure) (Value.closureCell ⟨heap.next⟩))
          (HeapTable.reserve_project heap 1)
      | cons => rfl
    | exec => exact invokeStockExecWith_project heap none arguments
    | range =>
      have finiteHeap : preparation.project heap = heap.project := rfl
      have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
      simp only [invokeImmediate, invokeStockRangeWith, finiteHeap, ordinaryHeap]
      cases prepareStockRange heap.project some arguments with
      | error => rfl
      | ok _ => exact allocateReference_project heap _ _
    | _ => exact withHeap_project heap _
  | stockIterator operation =>
    cases operation with
    | iter => exact applyIteratorAction_project heap _
    | next =>
      cases arguments with
      | nil => rfl
      | cons first rest =>
        cases rest with
        | nil => exact advanceIteratorWith_project globals heap first table
        | cons => exact applyIteratorAction_project heap _
  | boundIteratorNext id =>
    have finiteHeap : preparation.project heap = heap.project := rfl
    have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
    simp only [invokeImmediate, finiteHeap, ordinaryHeap]
    split
    · exact resumeFunctionGenerator_project globals heap id _ table
    · exact applyIteratorAction_project heap _
  | stockList => exact applyFlatList_project heap _
  | stockDict => exact invokeStockDict_project heap arguments
  | stockSet => exact applyStockSet_project heap _
  | boundDictionary method object => exact invokeBoundDictionary_project heap method object arguments
  | classMethodAccess access =>
    cases access with
    | bound _ => rfl
    | getter wrapper =>
      have finiteHeap : preparation.project heap = heap.project := rfl
      have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
      simp only [invokeImmediate, invokeClassMethodGet, finiteHeap, ordinaryHeap]
      cases ClassMethod.prepareGet heap.project wrapper arguments with
      | error => rfl
      | ok method => exact congrArg (EStateM.Result.ok (ε := Failure) _) (allocate_project heap _)
  | assertRaises onReturn => exact expectNativeException_project heap onReturn arguments globals table
  | _ => first | rfl | exact withHeap_project heap _

private theorem invokePrepared_project (heap : HeapTable) (callee : Value) (arguments : List Value)
    (globals : GlobalLookup) :
    Try.mapReached HeapTable.project (invokePrepared preparation heap callee arguments globals) =
      invokePrepared Preparation.ordinary heap.project callee arguments globals := by
  unfold invokePrepared
  cases h : callee.nativeCallable? with
  | none => cases callee <;> rfl
  | some native =>
    cases native <;> first
      | rfl
      | exact stockObject_project heap _
      | exact linkedClass_project heap _ _
      | exact withHeap_project heap _
      | exact invokeImmediate_project heap _ _ globals

private theorem prepareArguments_project {α β : Type}
    {finite : α → EStateM Failure HeapTable β} {ordinary : α → EStateM Failure Heap β}
    (agrees : ∀ input heap, Try.mapReached HeapTable.project (finite input heap) = ordinary input heap.project)
    (inputs : List α) (heap : HeapTable) :
    Try.mapReached HeapTable.project (prepareArguments finite inputs heap) =
      prepareArguments ordinary inputs heap.project := by
  induction inputs generalizing heap with
  | nil => rfl
  | cons input inputs ih =>
    simp only [prepareArguments, ← agrees]
    cases finite input heap with
    | error => rfl
    | ok value reached =>
      have rest := ih reached
      simp only [Try.mapReached]
      rw [← rest]
      cases prepareArguments finite inputs reached <;> rfl

private theorem prepareCall_project
    {finiteCallee : EStateM Failure HeapTable Value} {ordinaryCallee : EStateM Failure Heap Value}
    {finiteArgs : EStateM Failure HeapTable (List Value)} {ordinaryArgs : EStateM Failure Heap (List Value)}
    (callee : ∀ heap, Try.mapReached HeapTable.project (finiteCallee heap) = ordinaryCallee heap.project)
    (args : ∀ heap, Try.mapReached HeapTable.project (finiteArgs heap) = ordinaryArgs heap.project)
    (heap : HeapTable) :
    Try.mapReached HeapTable.project (prepareCall finiteCallee finiteArgs heap) =
      prepareCall ordinaryCallee ordinaryArgs heap.project := by
  simp only [prepareCall, ← callee]
  cases finiteCallee heap with
  | error => rfl
  | ok value reached =>
    have rest := args reached
    simp only [Try.mapReached]
    rw [← rest]
    cases finiteArgs reached <;> rfl

private theorem preparedArgument_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (input : PreparedArgument layout) (heap : HeapTable) :
    Try.mapReached HeapTable.project (input.evalWith preparation globals frame heap) =
      input.evalWith Preparation.ordinary globals frame heap.project := by
  cases input with
  | name => exact withHeap_project heap _
  | text | atom => rfl
  | nullaryCall callee =>
    change Try.mapReached HeapTable.project (match callee.evalIn globals heap.project frame with
      | .ok saved => invokePrepared preparation heap saved [] globals
      | .error failure => .error failure heap) = _
    simp only [PreparedArgument.evalWith, Preparation.ordinary, id_eq]
    cases callee.evalIn globals heap.project frame with
    | ok saved => exact invokePrepared_project heap saved [] globals
    | error => rfl

open Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector (readInputs prepareWith entries?) in
theorem prepareKeywordCollector_project (heap : HeapTable) (read : Heap → String → Except Failure Value)
    (inputs : List (String × Core.Module.Dictionary.Argument)) :
    Try.mapReached HeapTable.project (prepareWith preparation (fun h => read h.project) inputs heap) =
      prepareWith Preparation.ordinary read inputs heap.project := by
  cases reads : readInputs (read heap.project) inputs with
  | error => simp [prepareWith, reads, Try.mapReached]
  | ok values =>
    simp only [prepareWith, reads]
    by_cases unique : (values.map Prod.fst).Nodup
    · simp only [unique, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      cases entries? values with
      | none => rfl
      | some entries =>
        change EStateM.Result.ok (ε := Failure) (⟨heap.next⟩ : Core.Module.Dictionary.Object)
          (preparation.allocate heap (.dictionaryData entries)).project =
          .ok ⟨heap.next⟩ (Preparation.ordinary.allocate heap.project (.dictionaryData entries))
        rw [allocate_project]
    · simp [unique, Try.mapReached]

open Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector (packTailWith) in
private theorem packTailWith_project (heap : HeapTable) (present : Bool) (tail : List Core.Module.Value) :
    let packed := packTailWith preparation heap present tail
    (packed.1, packed.2.project) = packTailWith Preparation.ordinary heap.project present tail := by
  cases present <;> cases tail <;> try rfl
  rename_i first rest
  let elements : List Core.Module.TupleDispatch.Element := (first :: rest).map .scalar
  change (_, (preparation.allocate heap (.tuple elements)).project) =
    (_, Preparation.ordinary.allocate heap.project (.tuple elements))
  rw [allocate_project]
  rfl

open Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector (prepareFixedWith entries? packTailWith allocateWith) in
theorem prepareFixedKeywordCollector_project (heap : HeapTable)
    (signature : Call.FixedKeywordCollector.Signature) (actuals : Call.FixedKeywordCollector.Actuals) :
    Try.mapReached HeapTable.project (prepareFixedWith preparation heap signature actuals) =
      prepareFixedWith Preparation.ordinary heap.project signature actuals := by
  cases selected : Call.FixedKeywordCollector.bind signature actuals with
  | error => simp [prepareFixedWith, selected, Try.mapReached]
  | ok bound =>
    simp only [prepareFixedWith, selected]
    split
    · cases tailEq : bound.positionalTail.mapM Value.scalar? with
      | none => rfl
      | some tail =>
        cases entries? bound.excess with
        | none => rfl
        | some entries =>
          have projected := packTailWith_project heap signature.collectPositionals tail
          cases packedEq : packTailWith preparation heap signature.collectPositionals tail with
          | mk rest packed =>
            simp only [packedEq] at projected
            cases signature.collectKeywords
            · simp [packedEq, ← projected, Try.mapReached]
            · simp [packedEq, ← projected, allocateWith, Try.mapReached, allocate_project]
              rfl
    · rfl

open Silmaril.Languages.Python.Core.Closure.Executor.ClassPrepare
  (evalKeywordWith buildInvocationWith bindHeader Header Binding Invocation)

private theorem keywordEval_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (entry : String × PreparedArgument layout) (heap : HeapTable) :
    Try.mapReached HeapTable.project (evalKeywordWith preparation globals frame entry heap) =
      evalKeywordWith Preparation.ordinary globals frame entry heap.project := by
  simp only [evalKeywordWith, ← preparedArgument_project]
  cases entry.2.evalWith preparation globals frame heap <;> rfl

private theorem invocation_project (heap : HeapTable) (name : String) (binding : Binding) :
    Try.mapReached HeapTable.project (buildInvocationWith preparation heap name binding) =
      buildInvocationWith Preparation.ordinary heap.project name binding := by
  simp only [buildInvocationWith, Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector.allocateWith,
    preparation, Preparation.ordinary]
  split
  · exact congrArg (EStateM.Result.ok (ε := Failure) _) (allocate_project heap _)
  · rfl

private theorem classHeader_project {layout : Layout} (rows : CodeRows) (globals : GlobalLookup)
    (builder : Class.Builder) (frame : Frame layout) (header : Header layout) (heap : HeapTable) :
    Try.mapReached HeapTable.project (header.prepareWith preparation rows.project globals builder frame heap) =
      header.prepareWith Preparation.ordinary rows.project globals builder frame heap.project := by
  cases builder <;> simp only [Header.prepareWith]
  · rfl
  · split
    · rfl
    · rw [← prepareArguments_project (keywordEval_project globals frame)]
      cases prepareArguments (evalKeywordWith preparation globals frame) header.keywords heap with
      | error => rfl
      | ok values reached =>
        simp only [Try.mapReached, show preparation.project reached = reached.project from rfl,
          show Preparation.ordinary.project reached.project = reached.project from rfl]
        cases bindHeader rows.project reached.project values with
        | error => rfl
        | ok binding => exact invocation_project reached header.name binding
  · rfl
  · rfl

private theorem commitFlatListCall_project (heap : HeapTable)
    (method : FlatListMethod) (object : FlatList) (argument : Value) :
    Try.mapReached HeapTable.project (commitFlatListCall preparation heap method object argument) =
      commitFlatListCall Preparation.ordinary heap.project method object argument := by
  have finiteHeap : preparation.project heap = heap.project := rfl
  have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
  simp only [commitFlatListCall, finiteHeap, ordinaryHeap]
  cases prepareFlatListCall heap.project method object argument with
  | error => rfl
  | ok update =>
    simp only []
    rw [← applyHeapUpdateWith_project]
    cases applyHeapUpdateWith preparation heap update <;> rfl

private theorem applyListDisplay_project (heap : HeapTable) (values : List Value) :
    Try.mapReached HeapTable.project (applyListDisplay preparation heap values) =
      applyListDisplay Preparation.ordinary heap.project values := by
  have finiteHeap : preparation.project heap = heap.project := rfl
  have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
  simp only [applyListDisplay, finiteHeap, ordinaryHeap]
  cases values.mapM (prepareListMember heap.project) with
  | error => rfl
  | ok members =>
    simp only [allocateListMembers, finiteHeap, ordinaryHeap]
    cases members.mapM ListMember.atom? with
    | none =>
      exact congrArg (EStateM.Result.ok (ε := Failure) (Value.flatList ⟨heap.next, []⟩))
        (allocate_project heap (.nestedListData ⟨heap.next, []⟩ members))
    | some items => exact applyFlatList_project heap (.ok items)

private theorem listDisplayItem_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (item : ListDisplayItem (TupleItem layout)) (heap : HeapTable) :
    Try.mapReached HeapTable.project (evalListDisplayItemWith preparation globals frame item heap) =
      evalListDisplayItemWith Preparation.ordinary globals frame item heap.project := by
  cases item with
  | item value => exact withHeap_project heap _
  | child items => exact applyFlatList_project heap _

private theorem evalPreparedWith_project {layout : Layout} (globals : GlobalLookup)
    (frame : Frame layout) (callee : NameRead layout) (arguments : List (PreparedArgument layout))
    (heap : HeapTable) {finiteInvoke : HeapTable → Value → List Value → EStateM.Result Failure HeapTable Value}
    {ordinaryInvoke : Heap → Value → List Value → EStateM.Result Failure Heap Value}
    (agrees : ∀ reached saved values,
      Try.mapReached HeapTable.project (finiteInvoke reached saved values) =
        ordinaryInvoke reached.project saved values) :
    Try.mapReached HeapTable.project
      (evalPreparedWith preparation globals frame callee arguments finiteInvoke heap) =
        evalPreparedWith Preparation.ordinary globals frame callee arguments ordinaryInvoke heap.project := by
  simp only [evalPreparedWith]
  let read := (callee.evalIn globals · frame)
  have readProject (before : HeapTable) :
      Try.mapReached HeapTable.project (readHeap preparation read before) =
        readHeap Preparation.ordinary read before.project :=
    withHeap_project before (read before.project)
  rw [← prepareCall_project readProject
    (prepareArguments_project (preparedArgument_project globals frame) arguments) heap]
  cases prepareCall (readHeap preparation read)
      (prepareArguments (PreparedArgument.evalWith preparation globals frame) arguments) heap with
  | error => rfl
  | ok inputs reached => exact agrees reached inputs.1 inputs.2

theorem evalTupleLen_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (callee actual : NameRead layout) (heap : HeapTable) :
    Try.mapReached HeapTable.project (evalTupleLen preparation globals frame callee actual heap) =
      evalTupleLen Preparation.ordinary globals frame callee actual heap.project :=
  evalPreparedWith_project globals frame callee [.name actual] heap (fun reached _ _ => withHeap_project reached _)

private theorem allocateTrackedTuple_project (heap : HeapTable)
    (items : List Core.Module.TupleDispatch.Element) (origin : Bool) :
    Try.mapReached HeapTable.project (allocateTrackedTuple preparation heap origin items) =
      allocateTrackedTuple Preparation.ordinary heap.project origin items := by
  cases items with
  | nil => rfl
  | cons head tail =>
    simp only [allocateTrackedTuple, Try.mapReached]
    rw [allocate_project]
    rfl

private theorem evalWith_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (operand : Operand layout) (heap : HeapTable) :
    Try.mapReached HeapTable.project (operand.evalWith preparation globals frame heap) =
      operand.prepareIn globals heap.project frame := by
  induction operand generalizing heap with
  | closure code select =>
    let fn := frame.closure code select
    change Try.mapReached HeapTable.project (createClosureWith preparation heap fn) =
      createClosureWith Preparation.ordinary heap.project fn
    unfold createClosureWith
    split
    · rfl
    · change (Try.mapReached HeapTable.project (if fn.captures.toList.all
          (fun cell => (heap.project.lookup cell).isSome) then _ else _)) =
        (if fn.captures.toList.all (fun cell => (heap.project.lookup cell).isSome) then _ else _)
      split
      · exact allocateReference_project heap _ _
      · rfl
  | preparedCall callee arguments =>
    exact evalPreparedWith_project globals frame callee arguments heap
      (fun heap saved values => invokePrepared_project heap saved values globals)
  | tupleLen callee actual => exact evalTupleLen_project globals frame callee actual heap
  | classTest callee subject expected =>
    exact evalPreparedWith_project globals frame callee (subject :: expected) heap
      (fun reached _ _ => withHeap_project reached _)
  | shortCircuit isOr left right ihLeft ihRight =>
    simp only [Operand.prepareIn, Operand.evalWith, bind, EStateM.bind] at ihLeft ihRight ⊢
    rw [← ihLeft]
    cases left.evalWith preparation globals frame heap with
    | error => rfl
    | ok value reached =>
      have finiteHeap : preparation.project reached = reached.project := rfl
      have ordinaryHeap : Preparation.ordinary.project reached.project = reached.project := rfl
      simp only [Try.mapReached, readHeap, withHeap, finiteHeap, ordinaryHeap]
      cases Core.Closure.Executor.checkedOperandTruth reached.project value with
      | error => rfl
      | ok taken =>
        by_cases stop : taken = isOr
        · simp only [stop, ite_true]
          rfl
        · simp only [stop, ite_false]
          exact ihRight reached
  | stockEquality _ left right ihLeft ihRight
  | sequenceIndex left right ihLeft ihRight
  | tupleIndex left right ihLeft ihRight
  | closureIndex left right ihLeft ihRight
  | flatListEqual left right ihLeft ihRight
  | binaryInt op left right ihLeft ihRight
  | dictionaryMembership op left right ihLeft ihRight =>
    simp only [Operand.prepareIn, Operand.evalWith, bind, EStateM.bind] at ihLeft ihRight ⊢
    rw [← ihLeft]
    cases left.evalWith preparation globals frame heap with
    | error => rfl
    | ok lhs reached =>
      simp only [Try.mapReached]
      rw [← ihRight]
      cases right.evalWith preparation globals frame reached with
      | error => rfl
      | ok rhs after => exact withHeap_project after _
  | assertionTuple items =>
    simp only [Operand.prepareIn, Operand.evalWith, Core.Closure.Executor.evalAssertionTupleWith,
      show preparation.project heap = heap.project from rfl,
      show Preparation.ordinary.project heap.project = heap.project from rfl]
    cases Core.Closure.Executor.prepareAssertionMembers globals heap.project frame items with
    | error => rfl
    | ok elements =>
      cases elements with
      | nil => rfl
      | cons first rest =>
        exact congrArg (EStateM.Result.ok (ε := Failure) _) (allocate_project heap _)
  | dictionaryTuple members =>
    simp only [Operand.prepareIn, Operand.evalWith, Core.Closure.Executor.evalDictionaryTupleWith,
      show preparation.project heap = heap.project from rfl,
      show Preparation.ordinary.project heap.project = heap.project from rfl]
    cases Core.Closure.Executor.prepareDictionaryTuple heap.project frame members with
    | error => rfl
    | ok value => exact congrArg (EStateM.Result.ok (ε := Failure) value) (allocate_project heap value)
  | listPairTuple left right ihLeft ihRight =>
    simp only [Operand.prepareIn, Operand.evalWith, bind, EStateM.bind] at ihLeft ihRight ⊢
    rw [← ihLeft]
    cases left.evalWith preparation globals frame heap with
    | error => rfl
    | ok lhs reached =>
      simp only [Try.mapReached]
      rw [← ihRight]
      cases right.evalWith preparation globals frame reached with
      | error => rfl
      | ok rhs after =>
        change Try.mapReached HeapTable.project (Core.Closure.Executor.finishListPairTuple preparation after lhs rhs) =
          Core.Closure.Executor.finishListPairTuple Preparation.ordinary after.project lhs rhs
        simp only [Core.Closure.Executor.finishListPairTuple, show preparation.project after = after.project from rfl,
          show Preparation.ordinary.project after.project = after.project from rfl]
        split
        · exact congrArg (EStateM.Result.ok (ε := Failure) _) (allocate_project after _)
        · rfl
  | flatListCall method receiver argument ihReceiver ihArgument =>
    simp only [Operand.prepareIn, Operand.evalWith, bind, EStateM.bind] at ihReceiver ihArgument ⊢
    rw [← ihReceiver]
    cases receiver.evalWith preparation globals frame heap with
    | error => rfl
    | ok value reached =>
      change Try.mapReached HeapTable.project
        ((readHeap preparation (fun h => checkFlatListMethodReceiver h method value) >>= _) reached) =
        ((readHeap Preparation.ordinary (fun h => checkFlatListMethodReceiver h method value) >>= _) reached.project)
      simp only [readHeap, withHeap, bind, EStateM.bind]
      have finiteHeap : preparation.project reached = reached.project := rfl
      have ordinaryHeap : Preparation.ordinary.project reached.project = reached.project := rfl
      simp only [finiteHeap, ordinaryHeap]
      cases checkFlatListMethodReceiver reached.project method value with
      | error => rfl
      | ok saved =>
        simp only [Try.mapReached]
        rw [← ihArgument]
        cases argument.evalWith preparation globals frame reached with
        | error => rfl
        | ok input after => exact commitFlatListCall_project after method saved input
  | stockNot receiver ih | checkedTruth _ receiver ih
  | readReceiverAttribute receiver _ ih | textPartition _ _ receiver ih =>
    simp only [Operand.prepareIn, Operand.evalWith, bind, EStateM.bind] at ih ⊢
    rw [← ih]
    cases receiver.evalWith preparation globals frame heap with
    | error => rfl
    | ok _ reached => exact withHeap_project reached _
  | classObservation _ => exact withHeap_project heap _
  | preparedClassBody receiver plan => exact evalPreparedClassBody_project globals frame heap receiver plan
  | explicitTypeNew call => exact explicitTypeNew_project globals heap frame call
  | stockTypeCall call => exact stockTypeCall_project globals heap frame call
  | localModuleRead operation =>
    cases operation with
    | resolveChild link bindLeaf =>
      have finiteHeap : preparation.project heap = heap.project := rfl
      have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
      simp only [Operand.prepareIn, Operand.evalWith, LocalModuleRead.prepareWith, finiteHeap, ordinaryHeap]
      cases link.resolve with
      | error => rfl
      | ok modules =>
        rcases modules with ⟨parent, child⟩
        simp only [Try.mapReached]
        by_cases loaded : (loadedLocalModule? heap.project child.name).isSome = true
        · simp only [loaded, ite_true]
        · simp only [loaded, Bool.false_eq_true, ite_false, allocate_project]
    | resolveCold plan =>
      have finiteHeap : preparation.project heap = heap.project := rfl
      have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
      simp only [Operand.prepareIn, Operand.evalWith, LocalModuleRead.prepareWith, finiteHeap, ordinaryHeap]
      cases coldLoad heap.project plan with
      | error => rfl
      | ok imported =>
        rcases imported with ⟨parent, child⟩
        cases child with
        | none => rfl
        | some => simp only [Try.mapReached, allocate_project]
    | _ => exact withHeap_project heap _
  | instanceDictionary receiver => exact readDictionaryWith_project globals frame receiver heap
  | setDisplay _ | setAlgebra _ _ _ => exact applyStockSet_project heap _
  | nestedListDisplay items =>
    simp only [Operand.prepareIn, Operand.evalWith, evalNestedListDisplayWith]
    rw [← prepareArguments_project (listDisplayItem_project globals frame) items heap]
    cases prepareArguments (evalListDisplayItemWith preparation globals frame) items heap with
    | error => rfl
    | ok values reached => exact applyListDisplay_project reached values
  | flatListDisplay items => exact applyFlatList_project heap _
  | explicitRangeList _ | explicitRangeListStop _ => exact applyFlatList_project heap _
  | storeDictionaryLoopItem receiver index source =>
    have finiteHeap : preparation.project heap = heap.project := rfl
    have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
    simp only [Operand.prepareIn, Operand.evalWith, finiteHeap, ordinaryHeap]
    cases prepareDictionaryLoopItem heap.project globals frame receiver index source with
    | error => rfl
    | ok update =>
      simp only [applyDictionaryLoopItem]
      rw [← applyHeapUpdateWith_project]
      cases applyHeapUpdateWith preparation heap update <;> rfl
  | identityGenerator _ => exact applyIteratorAction_project heap _
  | rangeStop stop =>
    have finiteHeap : preparation.project heap = heap.project := rfl
    have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
    simp only [Operand.prepareIn, Operand.evalWith, finiteHeap, ordinaryHeap]
    cases prepareRangeStop heap.project (fun name => (NameRead.global name).evalIn globals heap.project frame) stop with
    | error => rfl
    | ok _ => exact allocateReference_project heap _ _
  | textRsplit _ => exact applyFlatList_project heap _
  | flatListSliceChain plan => exact listSliceChain_project globals frame plan heap
  | augment op left right =>
    have finiteHeap : preparation.project heap = heap.project := rfl
    have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
    simp only [Operand.prepareIn, Operand.evalWith, evalAugmentWith, finiteHeap, ordinaryHeap]
    generalize h : (do
      let lhs ← frame.read heap.project left
      let rhs ← frame.read heap.project right
      prepareAugment heap.project op lhs rhs : Except Failure AugmentResult) = result
    cases result with
    | error => rfl
    | ok prepared =>
      cases prepared with
      | inl => rfl
      | inr contents => exact allocateTrackedTuple_project heap contents false
  | trackedTuple items origin =>
    have finiteHeap : preparation.project heap = heap.project := rfl
    have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
    simp only [Operand.prepareIn, Operand.evalWith, evalTrackedTupleWith, finiteHeap, ordinaryHeap]
    cases Silmaril.Languages.Python.Core.Closure.Executor.evalTrackedTupleContentsIn globals heap.project frame items origin with
    | error => rfl
    | ok contents => exact allocateTrackedTuple_project heap contents origin
  | dictionaryDisplay entries =>
    simpa only [Operand.prepareIn, Operand.evalWith] using applyDictionaryDisplay_project heap (.ok entries)
  | computedDictionary items =>
    have finiteHeap : preparation.project heap = heap.project := rfl
    have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
    simpa only [Operand.prepareIn, Operand.evalWith, finiteHeap, ordinaryHeap] using
      applyDictionaryDisplay_project heap (Core.Closure.Executor.evalComputedDictionaryIn globals heap.project frame items)
  | _ => first | rfl | exact withHeap_project heap _

theorem textRsplit_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (plan : Core.Text.Rsplit.Plan) (heap : HeapTable) :
    Try.mapReached HeapTable.project ((.textRsplit plan : Operand layout).evalWith
      preparation globals frame heap) = (.textRsplit plan : Operand layout).prepareIn globals heap.project frame :=
  evalWith_project globals frame (.textRsplit plan) heap

theorem listPairTuple_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (left right : Operand layout) (heap : HeapTable) :
    Try.mapReached HeapTable.project ((.listPairTuple left right : Operand layout).evalWith
      preparation globals frame heap) = (.listPairTuple left right : Operand layout).prepareIn
        globals heap.project frame :=
  evalWith_project globals frame (.listPairTuple left right) heap

theorem tupleIndex_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (receiver index : Operand layout) (heap : HeapTable) :
    Try.mapReached HeapTable.project ((.tupleIndex receiver index : Operand layout).evalWith
      preparation globals frame heap) = (.tupleIndex receiver index : Operand layout).prepareIn globals heap.project frame :=
  evalWith_project globals frame (.tupleIndex receiver index) heap

private theorem bind_project {α β : Type}
    (first : EStateM Failure HeapTable α) (first' : EStateM Failure Heap α)
    (next : α → EStateM Failure HeapTable β) (next' : α → EStateM Failure Heap β)
    (firstAgrees : ∀ heap, Try.mapReached HeapTable.project (first heap) = first' heap.project)
    (nextAgrees : ∀ value heap, Try.mapReached HeapTable.project (next value heap) = next' value heap.project)
    (heap : HeapTable) :
    Try.mapReached HeapTable.project ((first >>= next) heap) = (first' >>= next') heap.project := by
  simp only [bind, EStateM.bind, ← firstAgrees]
  cases first heap with
  | error => rfl
  | ok value reached => exact nextAgrees value reached

private theorem commitMutationWith_project
    (update : Heap → Except Failure Class.HeapUpdate) (heap : HeapTable) :
    Try.mapReached HeapTable.project (commitMutationWith preparation update heap) =
      commitMutationWith Preparation.ordinary update heap.project := by
  have finiteHeap : preparation.project heap = heap.project := rfl
  have ordinaryHeap : Preparation.ordinary.project heap.project = heap.project := rfl
  simp only [commitMutationWith, finiteHeap, ordinaryHeap]
  cases update heap.project with
  | error => rfl
  | ok update => exact applyHeapUpdateWith_project heap update

private theorem evalMutationWith_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (mutation : Class.Mutation (Operand layout)) (heap : HeapTable) :
    Try.mapReached HeapTable.project (evalMutationWith preparation globals frame mutation heap) =
      evalMutationWith Preparation.ordinary globals frame mutation heap.project := by
  have eval (operand : Operand layout) (before : HeapTable) :=
    evalWith_project globals frame operand before
  cases mutation <;> simp only [evalMutationWith]
  all_goals refine bind_project _ _ _ _ (eval _) (fun _ _ => ?_) _
  case deleteDictionary => apply commitMutationWith_project
  case augmentListInt => apply commitMutationWith_project
  all_goals refine bind_project _ _ _ _ (eval _) (fun _ _ => ?_) _
  case storeItem =>
    refine bind_project _ _ _ _ (eval _) (fun _ _ => ?_) _
    apply commitMutationWith_project
  all_goals apply commitMutationWith_project

private theorem evalClassPartWith_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (part : Class.BasePart (Operand layout)) (heap : HeapTable) :
    Try.mapReached HeapTable.project (evalClassPartWith preparation globals frame part heap) =
      evalClassPartWith Preparation.ordinary globals frame part heap.project := by
  cases part with
  | tupleDisplay items => exact prepareArguments_project (evalWith_project globals frame) items heap
  | single operand =>
    simp only [evalClassPartWith]
    have projected := evalWith_project globals frame operand heap
    unfold Operand.prepareIn at projected
    rw [← projected]
    cases operand.evalWith preparation globals frame heap <;> rfl
  | starred operand =>
    simp only [evalClassPartWith]
    have projected := evalWith_project globals frame operand heap
    unfold Operand.prepareIn at projected
    rw [← projected]
    cases operand.evalWith preparation globals frame heap with
    | error => rfl
    | ok value reached =>
      change Try.mapReached HeapTable.project (withHeap reached (expandClassStar reached.project value)) =
        withHeap reached.project (expandClassStar reached.project value)
      exact withHeap_project reached _

private theorem evalClassWith_project {layout : Layout} (globals : GlobalLookup) (builder : Class.Builder)
    (frame : Frame layout) (plan : Class.Plan layout (Operand layout)) (heap : HeapTable) :
    Try.mapReached HeapTable.project (evalClassWith preparation globals builder frame plan heap) =
      evalClassWith Preparation.ordinary globals builder frame plan heap.project := by
  simp only [evalClassWith, ← prepareArguments_project (evalClassPartWith_project globals frame)]
  split
  · rfl
  · cases prepareArguments (evalClassPartWith preparation globals frame) plan.bases heap with
    | error => rfl
    | ok bases reached =>
      simp only [Try.mapReached, ← prepareArguments_project (evalWith_project globals frame)]
      cases prepareArguments (Operand.evalWith preparation globals frame) plan.metaclass.toList reached with
      | error => rfl
      | ok metaclass after =>
        have projection : preparation.project after = after.project := rfl
        have ordinaryProjection : Preparation.ordinary.project after.project = after.project := rfl
        cases builder with
        | stock =>
          simp only [projection, ordinaryProjection]
          cases Class.buildFromBases (after.project.lookupGlobal globals) after.project frame plan
              bases.flatten metaclass.head? with
          | error => rfl
          | ok definition => simp [allocate_project]
        | _ => rfl

private theorem evalFixedClassWith_project {layout : Layout} (globals : GlobalLookup) (builder : Class.Builder)
    (frame : Frame layout) (plan : Class.FixedPlan layout (Operand layout)) (heap : HeapTable) :
    Try.mapReached HeapTable.project (evalFixedClassWith preparation globals builder frame plan heap) =
      evalFixedClassWith Preparation.ordinary globals builder frame plan heap.project := by
  simp only [evalFixedClassWith, ← prepareArguments_project (evalClassPartWith_project globals frame)]
  split
  · rfl
  · cases prepareArguments (evalClassPartWith preparation globals frame) plan.parts heap with
    | error => rfl
    | ok bases reached =>
      cases builder with
      | stock =>
        have projection : preparation.project reached = reached.project := rfl
        have ordinaryProjection : Preparation.ordinary.project reached.project = reached.project := rfl
        simp only [Try.mapReached, projection, ordinaryProjection]
        cases Class.buildFixed (reached.project.lookupGlobal globals) reached.project frame plan.name
            bases.flatten plan.assignments with
        | error => rfl
        | ok definition => simp [allocate_project]
      | _ => rfl

private theorem evalCallWith_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (callee : Operand layout) (arguments : List (Operand layout)) (heap : HeapTable) :
    Try.mapReached HeapTable.project (evalCallWith preparation globals frame callee arguments heap) =
      evalCallIn globals heap.project frame callee arguments :=
  prepareCall_project (evalWith_project globals frame callee)
    (prepareArguments_project (evalWith_project globals frame) arguments) heap

private theorem try_eval_project {layout : Layout} (globals : GlobalLookup)
    (environment : Snapshot layout) (operand : Operand layout) :
    Try.mapReached Snapshot.project ((tryOperations globals).eval environment operand) =
      (coreTryOperations globals).eval environment.project operand := by
  simp only [tryOperations, coreTryOperations, Snapshot.project]
  rw [← evalWith_project]
  cases operand.evalWith preparation globals environment.frame environment.heap <;> rfl

private theorem acquireIteration_project {layout : Layout} (globals : GlobalLookup)
    (env : Snapshot layout) (input : Value) :
    Try.mapReached Snapshot.project ((tryOperations globals).acquireIteration env input) =
      (coreTryOperations globals).acquireIteration env.project input := by
  let prepared := prepareLinkedIteration env.heap.project input
  have aligned := applyIteratorAction_project env.heap prepared
  change Try.mapReached Snapshot.project (Try.mapReached (fun heap => { env with heap })
      (applyIteratorAction preparation env.heap prepared)) =
    Try.mapReached (·, env.frame) (applyIteratorAction .ordinary env.heap.project prepared)
  rw [← aligned]
  cases applyIteratorAction preparation env.heap prepared <;> rfl

private theorem nextIteration_project {layout : Layout} (globals : GlobalLookup)
    (env : Snapshot layout) (input : Value) :
    Try.mapReached Snapshot.project ((tryOperations globals).nextIteration env input) =
      (coreTryOperations globals).nextIteration env.project input := by
  have aligned := advanceIteratorWith_project globals env.heap input
  change Try.mapReached Snapshot.project (Try.mapReached (fun heap => { env with heap })
      (finishIterationStep (advanceIteratorWith preparation globals env.heap input))) =
    Try.mapReached (·, env.frame) (finishIterationStep (advanceIteratorWith .ordinary globals env.heap.project input))
  rw [← aligned]
  cases advanceIteratorWith preparation globals env.heap input with
  | ok => rfl
  | error error heap =>
    simp only [Try.mapReached]
    cases error <;> try rfl
    case defined error =>
      cases error <;> try rfl
      rename_i instanceValue
      cases instanceValue <;> try rfl
      rename_i tag
      cases tag <;> rfl

private theorem finallyStep_project {layout : Layout} (globals : GlobalLookup) (environment : Snapshot layout)
    (cursor : Try.Finally.Cursor layout (Operand layout)) (next : CoreBody layout) (stack : Stack) :
    (finallyStep globals environment cursor next stack).project =
      coreFinallyStep globals environment.heap.project environment.frame cursor next stack := by
  let put := fun (env : Snapshot layout) name value => { env with heap := env.heap.writeGlobal name value }
  let putCore := fun (env : Call.Environment layout) name value => (env.1.writeGlobal name value, env.2)
  have aligned := Try.Finally.advance_project (leftGlobal := put) (rightGlobal := putCore)
    (try_eval_project globals) (fun _ => rfl) Snapshot.write_project (fun _ _ _ => rfl)
    (acquireIteration_project globals) (nextIteration_project globals) environment cursor
  change Transition.project (match Try.Finally.advance (tryOperations globals) put environment cursor with
    | .ok (.inr progress) reached => (none, State.running reached (.tryFinally progress next) stack)
    | .ok (.inl none) reached => (none, State.running reached next stack)
    | .ok (.inl (some value)) reached => (none, State.delivering reached.heap stack (.ok value))
    | .error failure reached => fail reached.heap stack failure) =
    match Try.Finally.advance (coreTryOperations globals) putCore environment.project cursor with
    | .ok (.inr progress) reached => (none, CoreState.running reached.1 reached.2 (.tryFinally progress next) stack)
    | .ok (.inl none) reached => (none, CoreState.running reached.1 reached.2 next stack)
    | .ok (.inl (some value)) reached => (none, CoreState.delivering reached.1 stack (.ok value))
    | .error failure reached => coreFail reached.1 stack failure
  rw [← aligned]
  cases Try.Finally.advance (tryOperations globals) put environment cursor with
  | error failure reached => exact fail_project reached.heap stack failure
  | ok progress reached =>
    cases progress with
    | inl returned => cases returned <;> rfl
    | inr => rfl

private theorem immediateCall_project (heap : HeapTable) (caller : Call.Saved Continuation)
    (stack : Stack) (arguments : List Value) (native : NativeCallable) (globals : GlobalLookup)
    (table : CodeTable) :
    Transition.project (match invokeImmediate preparation heap arguments native globals table with
      | .ok value reached => (none, .receiving reached caller stack (.ok value))
      | .error failure reached => fail reached stack failure) =
    match invokeImmediate Preparation.ordinary heap.project arguments native globals table with
      | .ok value reached => (none, .receiving reached caller stack (.ok value))
      | .error failure reached => coreFail reached stack failure := by
  rw [← invokeImmediate_project heap arguments native globals table]
  cases invokeImmediate preparation heap arguments native globals table with
  | ok => rfl
  | error failure reached => exact fail_project reached stack failure

private theorem invokeNative_project (rows : CodeRows) (heap : HeapTable) (caller : Call.Saved Continuation)
    (stack : Stack) (arguments : List Value) (native : NativeCallable) (globals : GlobalLookup) :
    (invokeNative rows heap caller stack arguments native globals).project =
      coreInvokeNative rows.project heap.project caller stack arguments native globals := by
  cases native with
  | stockObject => exact callStockObject_project heap caller stack arguments.length
  | linkedClass definition =>
    simp only [invokeNative, coreInvokeNative]
    cases prepareIntNew rows.project heap.project definition arguments.length with
    | error failure => exact fail_project heap stack failure
    | ok allocate =>
      cases allocate with
      | some fn =>
        simp only []
        rw [← Dispatch.dispatch_project rows (.function fn) (.linkedClass definition :: arguments)
          heap (intNewCaller caller) stack]
        cases Dispatch.dispatch rows (.function fn) (.linkedClass definition :: arguments)
            heap (intNewCaller caller) stack with
        | ok => rfl
        | error failure => exact failDispatch_project heap stack failure
      | none =>
        simp only []
        rw [← prepareLinkedClass_project]
        cases prepareLinkedClass preparation heap definition arguments.length true with
        | error failure reached => exact fail_project reached stack failure
        | ok result reached =>
          obtain ⟨instanceValue, init⟩ := result
          cases init with
          | none => rfl
          | some fn =>
            let callee := Value.function fn
            let operands := Value.linkedInstance instanceValue :: arguments
            let saved := initializerCaller caller instanceValue
            change Transition.project (match Dispatch.dispatch rows callee operands reached saved stack with
              | .ok active => (some (Event.enter callee), enter active)
              | .error failure => failDispatch reached stack failure) = _
            simp only [Try.mapReached]
            rw [← Dispatch.dispatch_project rows callee operands reached saved stack]
            cases Dispatch.dispatch rows callee operands reached saved stack with
            | ok => rfl
            | error failure => exact failDispatch_project reached stack failure
  | linkedInstance instanceValue =>
    simp only [invokeNative, coreInvokeNative]
    cases Class.instanceCall heap.project instanceValue with
    | error failure => exact fail_project heap stack failure
    | ok fn =>
      simp only []
      rw [← Dispatch.dispatch_project rows (.function fn) (.linkedInstance instanceValue :: arguments) heap caller stack]
      cases Dispatch.dispatch rows (.function fn) (.linkedInstance instanceValue :: arguments) heap caller stack with
      | ok => rfl
      | error failure => exact failDispatch_project heap stack failure
  | classMethodAccess access =>
    cases access with
    | getter _ => exact immediateCall_project heap caller stack arguments _ globals rows.project
    | bound method =>
      simp only [invokeNative, coreInvokeNative]
      cases ClassMethod.prepareBound heap.project method arguments with
      | error failure => exact fail_project heap stack failure
      | ok prepared =>
        obtain ⟨fn, owner⟩ := prepared
        simp only []
        rw [← Dispatch.dispatch_project rows (.function fn) [owner] heap caller stack]
        cases Dispatch.dispatch rows (.function fn) [owner] heap caller stack with
        | ok => rfl
        | error failure => exact failDispatch_project heap stack failure
  | boundMethod method =>
    simp only [invokeNative, coreInvokeNative]
    cases Class.instanceParts heap.project method.receiver with
    | error failure => exact fail_project heap stack failure
    | ok _ =>
      simp only []
      rw [← Dispatch.dispatch_project rows (.function method.function)
        (.linkedInstance method.receiver :: arguments) heap caller stack]
      cases Dispatch.dispatch rows (.function method.function) (.linkedInstance method.receiver :: arguments)
          heap caller stack with
      | ok => rfl
      | error failure => exact failDispatch_project heap stack failure
  | _ => exact immediateCall_project heap caller stack arguments _ globals rows.project

private theorem enter_project (active : Silmaril.Languages.Python.Core.Closure.Finite.Dispatch.Active CoreBody Continuation) :
    (enter active).project = coreEnter active.project := rfl

private theorem afterTry_project {layout : Layout} (outcome : Try.Outcome (Snapshot layout))
    (next : CoreBody layout) (stack : Stack) :
    (afterTry outcome next stack).project =
      coreAfterTry (outcome.map Snapshot.project) next stack := by
  obtain ⟨environment, result⟩ := outcome
  cases result with
  | ok result => cases result; rfl
  | error failure => exact fail_project environment.heap stack failure

private theorem invoke_project {layout : Layout} (rows : CodeRows) (globals : GlobalLookup)
    (environment : Snapshot layout) (callee : Operand layout) (arguments : List (Operand layout))
    (continuation : Continuation layout) (stack : Stack) :
    (invoke rows globals environment callee arguments continuation stack).project =
      coreInvoke rows.project globals environment.heap.project environment.frame callee arguments continuation stack := by
  simp only [invoke, coreInvoke, ← evalCallWith_project]
  cases evalCallWith preparation globals environment.frame callee arguments environment.heap with
  | error failure reached => exact fail_project reached stack failure
  | ok inputs reached =>
    obtain ⟨value, values⟩ := inputs
    let caller : Call.Saved Continuation := ⟨_, environment.frame, continuation⟩
    cases native : value.nativeCallable? with
    | some call =>
      simpa [Try.mapReached, native] using invokeNative_project rows reached caller stack values call globals
    | none =>
      simp only [Try.mapReached, native]
      have agrees := Dispatch.dispatch_project rows value values reached caller stack
      rw [← agrees]
      cases Dispatch.dispatch rows value values reached caller stack with
      | ok active => exact congrArg (fun state => (some (Event.enter value), state)) (enter_project active)
      | error failure => exact failDispatch_project reached stack failure

theorem advanceWith_project (rows : CodeRows) (globals : GlobalLookup) (builder : Class.Builder) (source : State) :
    (advanceWith rows globals builder source).map Transition.project = coreAdvanceWith rows.project globals builder source.project := by
  cases source with
  | running environment body stack =>
    cases body with
    | ret operand =>
      simp only [advanceWith, coreAdvanceWith, State.project, Option.map_some, ← evalWith_project]
      cases operand.evalWith preparation globals environment.frame environment.heap with
      | ok value reached => rfl
      | error failure reached => exact congrArg some (fail_project reached stack failure)
    | store destination operand next =>
      simp only [advanceWith, coreAdvanceWith, State.project, Option.map_some, ← evalWith_project]
      cases operand.evalWith preparation globals environment.frame environment.heap with
      | ok value reached => exact congrArg some (resumeStore_project ⟨reached, environment.frame⟩ destination value next stack)
      | error failure reached => exact congrArg some (fail_project reached stack failure)
    | storeGlobal name operand next =>
      simp only [advanceWith, coreAdvanceWith, State.project, Option.map_some, ← evalWith_project]
      cases operand.evalWith preparation globals environment.frame environment.heap with
      | ok => rfl
      | error failure reached =>
        exact congrArg some (fail_project reached stack failure)
    | storeDictionary destination entries next =>
      simp only [advanceWith, coreAdvanceWith, State.project, Option.map_some]
      rw [resumeStore_project, dictionary_heap_project]
      rfl
    | assert test next =>
      simp only [advanceWith, coreAdvanceWith, State.project, Option.map_some, ← evalWith_project]
      cases test.evalWith preparation globals environment.frame environment.heap with
      | ok value reached => cases truth : value.truth reached.project <;>
          simp [Try.mapReached, truth, Transition.project, State.project]
      | error failure reached => exact congrArg some (fail_project reached stack failure)
    | assertFreevars test next =>
      simp only [advanceWith, coreAdvanceWith, State.project, Option.map_some]
      cases test.evalIn rows.project globals environment.heap.project environment.frame with
      | ok passes => cases passes <;> rfl
      | error failure => exact congrArg some (failMetadata_project .freevars environment.heap stack failure)
    | assertCellvars test next =>
      simp only [advanceWith, coreAdvanceWith, State.project, Option.map_some]
      cases test.evalIn rows.project globals environment.heap.project environment.frame with
      | ok passes => cases passes <;> rfl
      | error failure => exact congrArg some (failMetadata_project .cellvars environment.heap stack failure)
    | assertCodeNames test next =>
      simp only [advanceWith, coreAdvanceWith, State.project, Option.map_some]
      cases test.evalIn rows.project globals environment.heap.project environment.frame with
      | ok passes => cases passes <;> rfl
      | error failure => exact congrArg some (failMetadata_project .codeNames environment.heap stack failure)
    | defineClass destination plan next =>
      simp only [advanceWith, coreAdvanceWith, afterClass, State.project, Option.map_some, ← evalClassWith_project]
      cases evalClassWith preparation globals builder environment.frame plan environment.heap with
      | ok value reached => exact congrArg some (resumeStore_project ⟨reached, environment.frame⟩ destination value next stack)
      | error failure reached => exact congrArg some (fail_project reached stack failure)
    | mutate mutation next =>
      simp only [advanceWith, coreAdvanceWith, afterMutation, State.project, Option.map_some, ← evalMutationWith_project]
      cases evalMutationWith preparation globals environment.frame mutation environment.heap with
      | ok value reached => rfl
      | error failure reached => exact congrArg some (fail_project reached stack failure)
    | tryExcept plan next =>
      simp only [advanceWith, coreAdvanceWith, State.project, Option.map_some]
      rw [afterTry_project, Try.run_project (left := tryOperations globals)
        (right := coreTryOperations globals)
        (try_eval_project globals) (fun _ => rfl) (fun _ => rfl) Snapshot.write_project]
      rfl
    | tryFinally cursor next =>
      exact congrArg some (finallyStep_project globals environment cursor next stack)
    | tryClass destination classPlan plan next =>
      simp only [advanceWith, coreAdvanceWith, afterFixedClass, State.project, Option.map_some]
      rw [afterTry_project, Try.afterStore_project (left := tryOperations globals)
        (right := coreTryOperations globals)
        (try_eval_project globals) (fun _ => rfl) (fun _ => rfl) Snapshot.write_project]
      rw [← evalFixedClassWith_project]
      cases evalFixedClassWith preparation globals builder environment.frame classPlan environment.heap <;> rfl
    | tryCall callee plan next =>
      exact congrArg some (invoke_project rows globals environment callee [] none
        (Silmaril.Languages.Python.Core.Closure.Executor.protectedCaller environment.frame plan next :: stack))
    | invoke callee arguments continuation =>
      exact congrArg some (invoke_project rows globals environment callee arguments continuation stack)
  | delivering heap stack result => cases stack <;> rfl
  | receiving heap caller stack result =>
    simp only [advanceWith, coreAdvanceWith, State.project, Option.map_some, resumeCall, coreReceive]
    cases continuation : caller.continuation with
    | none => cases result <;> rfl
    | some resume =>
      obtain ⟨destination, body⟩ := resume
      cases destination with
      | protectedCall plan =>
        rw [afterTry_project, Try.afterCall_project (left := tryOperations globals)
          (right := coreTryOperations globals)
          (try_eval_project globals) (fun _ => rfl) (fun _ => rfl) Snapshot.write_project]
        rfl
      | store slot =>
        cases result with
        | ok value => exact congrArg some (resumeStore_project ⟨heap, caller.frame⟩ slot value body stack)
        | error => rfl
      | discard | assertEqual => cases result <;> rfl
      | intReturn operator stage =>
        cases result with
        | error => rfl
        | ok value =>
          cases settled : Silmaril.Languages.Python.Core.Closure.Executor.resumeIntReturn operator stage value with
          | ok resumed => cases resumed <;> simp only [settled] <;> rfl
          | error failure => simpa only [settled] using congrArg some (fail_project heap stack failure)
      | initializer instanceValue destination =>
        cases result with
        | error => rfl
        | ok value =>
          simp only [receiveInitializer, coreReceiveInitializer]
          cases Class.finishInitializer heap.project instanceValue value with
          | ok => rfl
          | error failure => exact congrArg some (fail_project heap stack failure)
      | intNew destination =>
        cases result with
        | error => rfl
        | ok value =>
          simp only [coreReceiveIntNew]
          cases finishIntNew value with
          | ok => rfl
          | error failure => exact congrArg some (fail_project heap stack failure)
  | finished heap result => rfl
  | faulted heap stack failure => rfl

theorem advanceIn_project (rows : CodeRows) (globals : GlobalLookup) (source : State) :
    (advanceIn rows globals source).map Transition.project =
      coreAdvance rows.project globals source.project :=
  advanceWith_project rows globals .missing source

theorem projectionIn (rows : CodeRows) (globals : GlobalLookup) :
    Projection (presentedIn rows globals) (semanticIn rows.project globals) State.project id where
  sound {source label target} step := by
    change advanceIn rows globals source = some (label, target) at step
    apply coreStepIff.mpr
    rw [← advanceIn_project rows globals source, step]
    rfl
  readback {source label target} step := by
    have agrees := coreStepIff.mp step
    rw [← advanceIn_project rows globals source] at agrees
    cases found : advanceIn rows globals source with
    | none =>
      rw [found] at agrees
      cases agrees
    | some pair =>
      obtain ⟨action, successor⟩ := pair
      rw [found] at agrees
      have eq : (action, successor.project) = (label, target) := Option.some.inj agrees
      exact ⟨action, successor, found, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

theorem stepIn_iff {rows : CodeRows} {globals : GlobalLookup} {source : State} {label : Option Event} {target : CoreState} :
    (semanticIn rows.project globals).Tr source.project label target ↔
      ∃ successor, advanceIn rows globals source = some (label, successor) ∧ successor.project = target := by
  rw [(projectionIn rows globals).step_iff]
  constructor
  · rintro ⟨action, successor, moved, rfl, projected⟩
    exact ⟨successor, moved, projected⟩
  · rintro ⟨successor, moved, projected⟩
    exact ⟨label, successor, moved, rfl, projected⟩

theorem executionIn_readback {rows : CodeRows} {globals : GlobalLookup} {source : State} {labels : List (Option Event)}
    {target : CoreState} {states : List CoreState}
    (run : (semanticIn rows.project globals).Execution source.project labels target states) :
    ∃ final witnesses, (presentedIn rows globals).Execution source labels final witnesses ∧
      witnesses.map State.project = states ∧ final.project = target := by
  obtain ⟨final, labels', witnesses, lifted, labelsEq, statesEq, targetEq⟩ :=
    (projectionIn rows globals).execution_readback run rfl
  simp only [List.map_id] at labelsEq
  subst labels'
  exact ⟨final, witnesses, lifted, statesEq, targetEq⟩

theorem runPrefixWith_project (rows : CodeRows) (globals : GlobalLookup) (builder : Class.Builder) (fuel : Nat) (source : State) :
    let next := runPrefixWith rows globals builder fuel source
    (next.1, next.2.project) = coreRunPrefixWith rows.project globals builder fuel source.project := by
  induction fuel generalizing source with
  | zero => rfl
  | succ fuel ih =>
    simp only [runPrefixWith, coreRunPrefixWith]
    rw [← advanceWith_project rows globals builder source]
    cases found : advanceWith rows globals builder source with
    | none => rfl
    | some next =>
      obtain ⟨label, target⟩ := next
      have agrees := ih target
      change (_, _) = (label.toList ++ (coreRunPrefixWith rows.project globals builder fuel target.project).1,
        (coreRunPrefixWith rows.project globals builder fuel target.project).2)
      rw [← agrees]

theorem runClassPrepare_project {layout : Layout} (rows : CodeRows) (globals : GlobalLookup)
    (builder : Class.Builder) (frame : Frame layout) (header : Header layout) (fuel : Nat) (heap : HeapTable) :
    runClassPrepare rows globals builder frame header fuel heap =
      Silmaril.Languages.Python.Core.Closure.Executor.ClassPrepare.run
        rows.project globals builder frame header fuel heap.project := by
  simp only [runClassPrepare, Silmaril.Languages.Python.Core.Closure.Executor.ClassPrepare.run,
    ← classHeader_project rows globals builder frame header heap]
  cases header.prepareWith preparation rows.project globals builder frame heap with
  | error => rfl
  | ok invocation reached =>
    simp only [Try.mapReached]
    exact congrArg
      (Silmaril.Languages.Python.Core.Closure.Executor.ClassPrepare.settle invocation)
      (runPrefixWith_project rows globals builder fuel (.running ⟨reached, frame⟩ (invocation.body layout) []))

open Silmaril.Languages.Python.Core.Closure.Executor.ClassNew (Input run settle)

private theorem classNewInvocation_project (rows : CodeRows) (input : Input) (heap : HeapTable) :
    Try.mapReached HeapTable.project (input.prepareWith preparation rows.project heap) =
      input.prepareWith Preparation.ordinary rows.project heap.project := by
  have hfinite : preparation.project heap = heap.project := rfl
  have hordinary : Preparation.ordinary.project heap.project = heap.project := rfl
  cases h : input.bind rows.project heap.project with
  | error => simp [Input.prepareWith, hfinite, hordinary, h, Try.mapReached]
  | ok wrapper =>
    simp only [Input.prepareWith, hfinite, hordinary, h]
    split
    · exact congrArg (EStateM.Result.ok (ε := Failure) _) (allocate_project heap _)
    · rfl

theorem runClassNew_project {layout : Layout} (rows : CodeRows) (globals : GlobalLookup)
    (frame : Frame layout) (input : Input) (fuel : Nat) (heap : HeapTable) :
    runClassNew rows globals frame input fuel heap = run rows.project globals frame input fuel heap.project := by
  simp only [runClassNew, run, ← classNewInvocation_project rows input heap]
  cases input.prepareWith preparation rows.project heap with
  | error => rfl
  | ok invocation reached =>
    simp only [Try.mapReached]
    exact congrArg (settle input)
      (runPrefixWith_project rows globals .stock fuel (.running ⟨reached, frame⟩ (invocation.body layout) []))

open Silmaril.Languages.Python.Core.Closure.Executor.ClassInit in
private theorem classInitInvocation_project (rows : CodeRows) (input : Input) (receiver : Value)
    (heap : HeapTable) :
    Try.mapReached HeapTable.project (prepareWith preparation rows.project input receiver heap) =
      prepareWith Preparation.ordinary rows.project input receiver heap.project := by
  have hfinite : preparation.project heap = heap.project := rfl
  have hordinary : Preparation.ordinary.project heap.project = heap.project := rfl
  cases h : bind rows.project heap.project input receiver with
  | error => simp [prepareWith, hfinite, hordinary, h, Try.mapReached]
  | ok hook =>
    cases hook with
    | none => simp [prepareWith, hfinite, hordinary, h, Try.mapReached]
    | some hook =>
      simp only [prepareWith, hfinite, hordinary, h]
      split
      · exact congrArg (EStateM.Result.ok (ε := Failure) _) (allocate_project heap _)
      · rfl

open Silmaril.Languages.Python.Core.Closure.Executor.ClassInit in
theorem runClassInit_project {layout : Layout} (rows : CodeRows) (globals : GlobalLookup)
    (frame : Frame layout) (input : Input) (receiver : Value) (fuel : Nat) (heap : HeapTable) :
    runClassInit rows globals frame input receiver fuel heap =
      Silmaril.Languages.Python.Core.Closure.Executor.ClassInit.run rows.project globals frame input receiver fuel heap.project := by
  simp only [runClassInit, Silmaril.Languages.Python.Core.Closure.Executor.ClassInit.run,
    ← classInitInvocation_project rows input receiver heap]
  cases prepareWith preparation rows.project input receiver heap with
  | error => rfl
  | ok candidate reached =>
    cases candidate with
    | none => rfl
    | some invocation =>
      simp only [Try.mapReached]
      exact congrArg (Silmaril.Languages.Python.Core.Closure.Executor.ClassInit.settle receiver)
        (runPrefixWith_project rows globals .stock fuel (.running ⟨reached, frame⟩ (invocation.body layout) []))

open Silmaril.Languages.Python.Core.Closure.Executor.ClassStatement
  (Plan Phase Reached liftResult liftCheck bodyAt invokeOrdinary settleState)

private theorem next_project {α β : Type} (prior : Reached HeapTable α) (before : Reached Heap α)
    (step : HeapTable → α → Reached HeapTable β) (next : Heap → α → Reached Heap β)
    (agrees : prior.project HeapTable.project = before)
    (localAgree : ∀ heap value, (step heap value).project HeapTable.project = next heap.project value) :
    (prior.next step).project HeapTable.project = before.next next := by
  rw [← agrees]
  obtain ⟨events, outcome⟩ := prior
  cases outcome with
  | error => rfl
  | ok value heap =>
    have sequel := localAgree heap value
    cases h : step heap value with
    | mk later reached =>
      rw [h] at sequel
      change (Reached.next (events, .ok value heap) step).project HeapTable.project =
        (Reached.next (events, .ok value heap.project) next)
      simp only [Reached.next, h, ← sequel]
      cases reached <;> rfl

private theorem liftResult_project {α : Type} (phase : Phase) (result : EStateM.Result Failure HeapTable α) :
    (liftResult phase result).project HeapTable.project = liftResult phase (Try.mapReached HeapTable.project result) := by
  cases result <;> rfl

private theorem bodyAt_project (globals : GlobalLookup) (heap : HeapTable)
    (object : Core.Module.Dictionary.Object) (body : Class.Prepared.Plan) :
    Try.mapReached HeapTable.project (bodyAt preparation globals heap object body) =
      bodyAt Preparation.ordinary globals heap.project object body := by
  simp only [bodyAt, show preparation.project heap = heap.project from rfl,
    show Preparation.ordinary.project heap.project = heap.project from rfl]
  split
  · rfl
  · split
    · rfl
    · split <;> exact finishPreparedClassBody_project heap _ _ _ _

private theorem settleClassHook_project (phase : Phase) (events : List Event) (state : State) :
    (Reached.project HeapTable.project (events, settleClassHook phase state)) = (events, settleState phase state.project) := by
  cases state with
  | finished _ result => cases result <;> rfl
  | _ => rfl

private theorem invokeClassHook_project (rows : CodeRows) (globals : GlobalLookup) (phase : Phase) (fuel : Nat)
    (heap : HeapTable) (body : Core.Closure.Executor.Body ⟨0, 0, 0⟩) :
    (invokeClassHook rows globals phase fuel heap body).project HeapTable.project =
      invokeOrdinary rows.project globals phase fuel heap.project body := by
  let start : State := .running ⟨heap, Core.Closure.Executor.ClassStatement.frame⟩ body []
  have agrees := runPrefixWith_project rows globals .stock fuel start
  change (Reached.project HeapTable.project ((runPrefixWith rows globals .stock fuel start).1,
    settleClassHook phase (runPrefixWith rows globals .stock fuel start).2)) =
    ((coreRunPrefixWith rows.project globals .stock fuel start.project).1,
      settleState phase (coreRunPrefixWith rows.project globals .stock fuel start.project).2)
  rw [← agrees]
  exact settleClassHook_project phase _ _

theorem runClassStatement_project (rows : CodeRows) (globals : GlobalLookup) (builder : Class.Builder)
    (plan : Plan) (fuel : Nat) (heap : HeapTable) :
    (runClassStatement rows globals builder plan fuel heap).project HeapTable.project =
      Core.Closure.Executor.ClassStatement.run rows.project globals builder plan fuel heap.project := by
  simp only [runClassStatement, Core.Closure.Executor.ClassStatement.run, Core.Closure.Executor.ClassStatement.runWith]
  apply next_project
  · rw [liftResult_project, classHeader_project]
  intro headerHeap prepared
  apply next_project
  · exact invokeClassHook_project rows globals _ _ _ _
  intro prepareHeap result
  apply next_project
  · change (liftCheck .prepare prepareHeap (prepared.checkedResult prepareHeap.project (.ok result))).project
        HeapTable.project = liftCheck .prepare prepareHeap.project (prepared.checkedResult prepareHeap.project (.ok result))
    cases prepared.checkedResult prepareHeap.project (.ok result) <;> rfl
  intro dictionaryHeap object
  apply next_project
  · rw [liftResult_project, bodyAt_project]
  intro bodyHeap _
  apply next_project
  · rw [liftResult_project, classNewInvocation_project]
  intro newHeap allocate
  apply next_project
  · exact invokeClassHook_project rows globals _ _ _ _
  intro allocationHeap allocated
  apply next_project
  · rw [liftResult_project, classInitInvocation_project]
  intro initHeap initializer
  cases initializer with
  | none => rfl
  | some init =>
    apply next_project
    · exact invokeClassHook_project rows globals _ _ _ _
    intro reached returned
    let checked := (Core.Closure.Executor.ClassInit.checkReturn reached.project returned).map (fun _ => allocated)
    change (liftCheck .initialize reached checked).project HeapTable.project = liftCheck .initialize reached.project checked
    cases checked <;> rfl

theorem runPrefixIn_project (rows : CodeRows) (globals : GlobalLookup) (fuel : Nat) (source : State) :
    let next := runPrefixIn rows globals fuel source
    (next.1, next.2.project) = coreRunPrefix rows.project globals fuel source.project :=
  runPrefixWith_project rows globals .missing fuel source

end Silmaril.Proofs.Languages.Python.Core.Closure.Finite.Executor
