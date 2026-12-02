module

public import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs
import Silmaril.Languages.Python.Core.Closure.Executor.Thms
import Silmaril.Languages.Python.Core.Closure.Try.Thms
import Silmaril.Languages.Python.Core.Closure.Thms
import Silmaril.Languages.Python.Core.Closure.Finite.Dispatch.Thms
import Silmaril.Languages.Python.Core.Closure.Finite.Thms
import Silmaril.Semantics.Operational.Projection.Thms

public section

namespace Silmaril.Proofs.Languages.Python.Core.Closure.Finite.Executor

open Silmaril.Languages.Python
open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Core.Closure.Finite
open Silmaril.Languages.Python.Core.Closure.Finite.Executor
open Silmaril.Languages.Python.Core.Closure.Executor
  (Continuation Event GlobalLookup MetadataFailure MetadataField Stack Operand NameRead PreparedArgument Preparation
    evalCallIn evalCallWith evalPreparedCall prepareArguments prepareCall invokePrepared withHeap readHeap
    callLinkedClass prepareLinkedClass initializerCaller evalClassBaseWith evalClassWith afterClass
    evalMutationWith commitMutationWith afterMutation applyHeapUpdateWith dictionaryWith readDictionaryWith
    linkedHasattrOperands? linkedHasattrWith applyIteratorAction invokeImmediate
    clearBoundDictionary prepareBoundDictionaryClear settleDictionaryExpectation expectDictionaryException)
open Silmaril.Languages.Python.Core.Closure.Executor renaming advanceWith → coreAdvanceWith, advanceIn → coreAdvance,
  fail → coreFail, failDispatch → coreFailDispatch, failMetadata → coreFailMetadata, resumeStore → coreResumeStore,
  enter → coreEnter, runPrefixIn → coreRunPrefix, runPrefixWith → coreRunPrefixWith, stepIn_iff → coreStepIff,
  callStockObject → coreCallStockObject, invokeNative → coreInvokeNative, receiveInitializer → coreReceiveInitializer,
  afterTry → coreAfterTry, tryOperations → coreTryOperations,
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
  cases resolved : Class.initializer heap.project definition with
  | error => simp [prepareLinkedClass, heapProjection, idProjection, resolved, Try.mapReached]
  | ok init =>
    cases init <;> cases enterInitializer <;> cases arity <;>
      simp [prepareLinkedClass, heapProjection, idProjection, resolved, Try.mapReached, allocate_project]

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

private theorem settleDictionaryExpectation_project (expected : ExceptionClass) (onReturn : Option String)
    (result : EStateM.Result Failure HeapTable Value) :
    Try.mapReached HeapTable.project (settleDictionaryExpectation expected onReturn result) =
      settleDictionaryExpectation expected onReturn (Try.mapReached HeapTable.project result) := by
  cases result with
  | ok => rfl
  | error failure reached =>
    cases failure with
    | defined error =>
      by_cases accepted : expected.catches error.classify
      · simp only [settleDictionaryExpectation, ite_eq_left accepted, Try.mapReached]
      · simp only [settleDictionaryExpectation, ite_eq_right accepted, Try.mapReached]
    | _ => rfl

private theorem expectDictionaryException_project (heap : HeapTable) (onReturn : Option String) (arguments : List Value) :
    Try.mapReached HeapTable.project (expectDictionaryException preparation heap onReturn arguments) =
      expectDictionaryException Preparation.ordinary heap.project onReturn arguments := by
  cases arguments with
  | nil => rfl
  | cons expected rest =>
    cases expected <;> try rfl
    case exceptionClass expected =>
      cases rest with
      | nil => rfl
      | cons callback arguments =>
        cases callback <;> try rfl
        case boundDictionaryClear object =>
          simp only [expectDictionaryException, settleDictionaryExpectation_project, clearBoundDictionary_project]

private theorem invokeImmediate_project (heap : HeapTable) (arguments : List Value) (native : NativeCallable) :
    Try.mapReached HeapTable.project (invokeImmediate preparation heap arguments native) =
      invokeImmediate Preparation.ordinary heap.project arguments native := by
  cases native with
  | stockHasattr =>
    simp only [invokeImmediate]
    cases linkedHasattrOperands? arguments with
    | none => exact withHeap_project heap _
    | some operands =>
      obtain ⟨instanceValue, name⟩ := operands
      exact linkedHasattrWith_project heap instanceValue name
  | stockIterator | boundIteratorNext => exact applyIteratorAction_project heap _
  | boundDictionaryClear object => exact clearBoundDictionary_project heap object _
  | assertRaises onReturn => exact expectDictionaryException_project heap onReturn arguments
  | _ => first | rfl | exact withHeap_project heap _

private theorem invokePrepared_project (heap : HeapTable) (callee : Value) (arguments : List Value) :
    Try.mapReached HeapTable.project (invokePrepared preparation heap callee arguments) =
      invokePrepared Preparation.ordinary heap.project callee arguments := by
  unfold invokePrepared
  cases h : callee.nativeCallable? with
  | none => cases callee <;> rfl
  | some native =>
    cases native <;> first
      | rfl
      | exact stockObject_project heap _
      | exact linkedClass_project heap _ _
      | exact withHeap_project heap _
      | exact invokeImmediate_project heap _ _

private theorem prepareArguments_project {α : Type}
    {finite : α → EStateM Failure HeapTable Value} {ordinary : α → EStateM Failure Heap Value}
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
  | text => rfl
  | nullaryCall callee =>
    change Try.mapReached HeapTable.project (match callee.evalIn globals heap.project frame with
      | .ok saved => invokePrepared preparation heap saved []
      | .error failure => .error failure heap) = _
    simp only [PreparedArgument.evalWith, Preparation.ordinary, id_eq]
    cases callee.evalIn globals heap.project frame with
    | ok saved => exact invokePrepared_project heap saved []
    | error => rfl

private theorem evalWith_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (operand : Operand layout) (heap : HeapTable) :
    Try.mapReached HeapTable.project (operand.evalWith preparation globals frame heap) =
      operand.prepareIn globals heap.project frame := by
  induction operand generalizing heap with
  | preparedCall callee arguments =>
    simp only [Operand.prepareIn, Operand.evalWith, evalPreparedCall]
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
    | ok inputs reached =>
      obtain ⟨saved, values⟩ := inputs
      exact invokePrepared_project reached saved values
  | binaryInt op left right ihLeft ihRight =>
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
  | instanceDictionary receiver => exact readDictionaryWith_project globals frame receiver heap
  | dictionaryDisplay entries =>
    exact congrArg (EStateM.Result.ok (ε := Failure) (Value.dictionary ⟨heap.next⟩))
      (allocate_project heap (.dictionaryData (Core.Module.Dictionary.build entries)))
  | _ => first | rfl | exact withHeap_project heap _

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
  all_goals refine bind_project _ _ _ _ (eval _) (fun _ _ => ?_) _
  case storeItem =>
    refine bind_project _ _ _ _ (eval _) (fun _ _ => ?_) _
    apply commitMutationWith_project
  all_goals apply commitMutationWith_project

private theorem evalClassBaseWith_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (base : Option (Operand layout)) (heap : HeapTable) :
    Try.mapReached HeapTable.project (evalClassBaseWith preparation globals frame base heap) =
      evalClassBaseWith Preparation.ordinary globals frame base heap.project := by
  cases base with
  | none => rfl
  | some operand =>
    simp only [evalClassBaseWith]
    have projected := evalWith_project globals frame operand heap
    unfold Operand.prepareIn at projected
    rw [← projected]
    cases operand.evalWith preparation globals frame heap <;> rfl

private theorem evalClassWith_project {layout : Layout} (globals : GlobalLookup) (builder : Class.Builder)
    (frame : Frame layout) (plan : Class.Plan layout (Operand layout)) (heap : HeapTable) :
    Try.mapReached HeapTable.project (evalClassWith preparation globals builder frame plan heap) =
      evalClassWith Preparation.ordinary globals builder frame plan heap.project := by
  simp only [evalClassWith, ← evalClassBaseWith_project]
  split
  · rfl
  · cases evalClassBaseWith preparation globals frame plan.base heap with
    | error => rfl
    | ok value reached =>
      have projection : preparation.project reached = reached.project := rfl
      have ordinaryProjection : Preparation.ordinary.project reached.project = reached.project := rfl
      simp only [Try.mapReached]
      cases builder with
      | stock =>
        simp only [projection, ordinaryProjection]
        cases Class.build globals reached.project frame plan.name value plan.assignments plan.method with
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

private theorem immediateCall_project (heap : HeapTable) (caller : Call.Saved Continuation)
    (stack : Stack) (arguments : List Value) (native : NativeCallable) :
    Transition.project (match invokeImmediate preparation heap arguments native with
      | .ok value reached => (none, .receiving reached caller stack (.ok value))
      | .error failure reached => fail reached stack failure) =
    match invokeImmediate Preparation.ordinary heap.project arguments native with
      | .ok value reached => (none, .receiving reached caller stack (.ok value))
      | .error failure reached => coreFail reached stack failure := by
  rw [← invokeImmediate_project]
  cases invokeImmediate preparation heap arguments native with
  | ok => rfl
  | error failure reached => exact fail_project reached stack failure

private theorem invokeNative_project (rows : CodeRows) (heap : HeapTable) (caller : Call.Saved Continuation)
    (stack : Stack) (arguments : List Value) (native : NativeCallable) :
    (invokeNative rows heap caller stack arguments native).project =
      coreInvokeNative rows.project heap.project caller stack arguments native := by
  cases native with
  | stockObject => exact callStockObject_project heap caller stack arguments.length
  | linkedClass definition =>
    rw [invokeNative, coreInvokeNative, ← prepareLinkedClass_project]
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
  | stockType => exact immediateCall_project heap caller stack arguments .stockType
  | assertEqual => exact immediateCall_project heap caller stack arguments .assertEqual
  | assertTrue => exact immediateCall_project heap caller stack arguments .assertTrue
  | assertFalse => exact immediateCall_project heap caller stack arguments .assertFalse
  | assertFail => exact immediateCall_project heap caller stack arguments .assertFail
  | stockHasattr => exact immediateCall_project heap caller stack arguments .stockHasattr
  | stockIsinstance => exact immediateCall_project heap caller stack arguments .stockIsinstance
  | stockStr => exact immediateCall_project heap caller stack arguments .stockStr
  | assertIn => exact immediateCall_project heap caller stack arguments .assertIn
  | stockIterator operation => exact immediateCall_project heap caller stack arguments (.stockIterator operation)
  | boundIteratorNext receiver => exact immediateCall_project heap caller stack arguments (.boundIteratorNext receiver)
  | boundDictionaryClear receiver => exact immediateCall_project heap caller stack arguments (.boundDictionaryClear receiver)
  | assertRaises onReturn => exact immediateCall_project heap caller stack arguments (.assertRaises onReturn)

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
    | invoke callee arguments continuation =>
      simp only [advanceWith, coreAdvanceWith, State.project, Option.map_some, ← evalCallWith_project]
      cases evalCallWith preparation globals environment.frame callee arguments environment.heap with
      | error failure reached => exact congrArg some (fail_project reached stack failure)
      | ok inputs reached =>
        obtain ⟨value, values⟩ := inputs
        let caller : Call.Saved Continuation := ⟨_, environment.frame, continuation⟩
        cases native : value.nativeCallable? with
        | some call =>
          simpa [Try.mapReached, native] using congrArg some (invokeNative_project rows reached caller stack values call)
        | none =>
          simp only [Try.mapReached, native]
          have agrees := Dispatch.dispatch_project rows value values reached caller stack
          rw [← agrees]
          cases Dispatch.dispatch rows value values reached caller stack with
          | ok active => exact congrArg (fun state => some (some (Event.enter value), state)) (enter_project active)
          | error failure => exact congrArg some (failDispatch_project reached stack failure)
  | delivering heap stack result => cases stack <;> rfl
  | receiving heap caller stack result =>
    cases result with
    | ok value =>
      cases continuation : caller.continuation with
      | none => simp [advanceWith, coreAdvanceWith, State.project, continuation, Transition.project]
      | some resume =>
        obtain ⟨destination, body⟩ := resume
        cases destination with
        | store slot =>
          simpa only [advanceWith, coreAdvanceWith, State.project, Option.map_some, continuation] using
            congrArg some (resumeStore_project ⟨heap, caller.frame⟩ slot value body stack)
        | discard =>
          simp [advanceWith, coreAdvanceWith, State.project, continuation, Transition.project]
        | initializer instanceValue destination =>
          simp only [advanceWith, coreAdvanceWith, State.project, continuation, Option.map_some,
            receiveInitializer, coreReceiveInitializer]
          cases Class.finishInitializer heap.project instanceValue value with
          | ok => rfl
          | error failure => exact congrArg some (fail_project heap stack failure)
    | error failure => rfl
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

theorem runPrefixIn_project (rows : CodeRows) (globals : GlobalLookup) (fuel : Nat) (source : State) :
    let next := runPrefixIn rows globals fuel source
    (next.1, next.2.project) = coreRunPrefix rows.project globals fuel source.project :=
  runPrefixWith_project rows globals .missing fuel source

end Silmaril.Proofs.Languages.Python.Core.Closure.Finite.Executor
