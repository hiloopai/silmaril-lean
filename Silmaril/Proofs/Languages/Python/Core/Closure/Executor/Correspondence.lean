module

public import Silmaril.Languages.Python.Core.Closure.Executor.Defs
public import Silmaril.Languages.Python.Core.Closure.Dispatch.Thms
public import Silmaril.Languages.Python.Core.Closure.Call.Thms
import Silmaril.Languages.Python.Core.Closure.Thms

public section

namespace Silmaril.Proofs.Languages.Python.Core.Closure.Executor

open Silmaril.Languages.Python
open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Core.Closure.Executor

variable {globals : GlobalLookup} {layout : Layout} {heap : Heap} {frame : Frame layout}

theorem invokeStockDict_live (heap : Heap) (object : Core.Module.Dictionary.Object)
    (entries : List Core.Module.Dictionary.Entry) (live : heap.dictionaryEntries? object = some entries) :
    let copy : Core.Module.Dictionary.Object := ⟨heap.next⟩
    let reached := (heap.allocate (.dictionaryData entries)).2
    invokeStockDict Preparation.ordinary heap some [.dictionary object] = .ok (.dictionary copy) reached ∧
      copy ≠ object ∧ reached.dictionaryEntries? copy = some entries ∧
      ∀ cell : CellId, cell.address < heap.next → reached.lookup cell = heap.lookup cell := by
  have below : object.address < heap.next := by
    by_contra! notLive
    simp [Heap.dictionaryEntries?, Heap.lookup, Nat.not_lt.mpr notLive] at live
  have fresh : (⟨heap.next⟩ : Core.Module.Dictionary.Object) ≠ object := by
    intro equal
    have address : heap.next = object.address := congrArg Core.Module.Dictionary.Object.address equal
    exact (Nat.ne_of_lt below) address.symm
  refine ⟨?_, fresh, ?_, fun cell liveCell => Heap.lookup_allocate_old heap _ cell liveCell⟩
  · simp [invokeStockDict, Preparation.ordinary, allocateReference, live]
  · have found : (heap.allocate (.dictionaryData entries)).2.lookup ⟨heap.next⟩ =
        some (some (.dictionaryData entries)) := Heap.lookup_allocate_new heap _
    simp [Heap.dictionaryEntries?, found]

theorem invokeStockExecWith_sourceError_keepsBuiltins {heap : Heap}
    {object caller : Core.Module.Dictionary.Object} {entries callerEntries : List Core.Module.Dictionary.NamespaceEntry}
    {source : Value} {failure : Failure}
    (targetLive : heap.namespaceDictionaryEntries? object = some entries)
    (missing : Core.Module.Dictionary.namespaceLookup entries execBuiltinsKey = none)
    (callerLive : heap.namespaceDictionaryEntries? caller = some callerEntries)
    (sourceError : checkExecSource (some source) = .error failure) :
    ∃ reached, invokeStockExecWith .ordinary heap (some caller) some [source, .dictionary object] =
        .error failure reached ∧
      reached.next = heap.next ∧
      readBoundDictionary some reached object .getItem [Value.ofTupleElement execBuiltinsKey] =
        .ok (.dictionary caller) := by
  have allocated : object.address < heap.next := by
    by_contra! outside
    simp [Heap.namespaceDictionaryEntries?, Heap.lookup, Nat.not_lt.mpr outside] at targetLive
  let entries' := entries ++ [(execBuiltinsKey, Core.Module.Dictionary.NamespaceValue.dictionary caller)]
  have data : namespaceDictionaryData entries' = .namespaceDictionaryData entries' := by
    simp [namespaceDictionaryData, entries', List.mapM_append, Core.Module.Dictionary.NamespaceValue.atom?]
  let reached : Heap := { heap with contents := fun address =>
    if address = object.address then some (.namespaceDictionaryData entries') else heap.contents address }
  have reachedEntries : reached.namespaceDictionaryEntries? object = some entries' := by
    simp [reached, Heap.namespaceDictionaryEntries?, Heap.lookup, allocated]
  refine ⟨reached, ?_, rfl, ?_⟩
  · have written : heap.write ⟨object.address⟩ (namespaceDictionaryData entries') = some reached := by
      simp [Heap.write, allocated, data, reached]
    have prepared : prepareExecNamespace heap (some caller) object =
        .ok ⟨some caller, some (execNamespaceUpdate object entries')⟩ := by
      simp [prepareExecNamespace, targetLive, missing, callerLive, entries', Pure.pure, Except.pure]
    simp [invokeStockExecWith, stockExecTarget, Preparation.ordinary, prepared,
      applyHeapUpdateWith, execNamespaceUpdate, written, executeStockExecText, sourceError,
      Pure.pure, Except.pure]
  · simp [readBoundDictionary, reachedEntries, entries', execBuiltinsKey, Value.ofTupleElement,
      Core.Module.Dictionary.namespaceLookup, Core.Module.dictionaryLookup, Core.Module.TupleDispatch.Element.equal,
      Value.tupleElement?, Heap.readNamespaceValue]

private theorem readMetadata_iff {field : MetadataField} {table : CodeTable} {fn : Function}
    {names : List String} : readMetadata field table (.function fn) = .ok names ↔
      ∃ definition, Dispatch.Resolves table fn.code definition ∧ field.select definition = some names := by
  simp only [← Dispatch.resolve_iff]
  cases resolved : Dispatch.resolve table fn.code with
  | error error => simp [readMetadata, resolved]
  | ok definition =>
    cases tuple : field.select definition <;> simp [readMetadata, resolved, tuple]

theorem readFreevars_iff {table : CodeTable} {fn : Function} {names : List String} :
    readFreevars table (.function fn) = .ok names ↔
      ∃ definition, Dispatch.Resolves table fn.code definition ∧ definition.freevars = some names :=
  readMetadata_iff (field := .freevars)

theorem readCellvars_iff {table : CodeTable} {fn : Function} {names : List String} :
    readCellvars table (.function fn) = .ok names ↔
      ∃ definition, Dispatch.Resolves table fn.code definition ∧ definition.cellvars = some names :=
  readMetadata_iff (field := .cellvars)

theorem readCodeNames_iff {table : CodeTable} {fn : Function} {names : List String} :
    readCodeNames table (.function fn) = .ok names ↔
      ∃ definition, Dispatch.Resolves table fn.code definition ∧
        definition.codeNames = some ⟨.cpython3135ExecOptimize0, names⟩ := by
  rw [readMetadata_iff]
  refine exists_congr fun definition => and_congr_right fun _ => ?_
  cases tuple : definition.codeNames with
  | none => simp [MetadataField.select, tuple]
  | some metadata =>
    obtain ⟨profile, names⟩ := metadata
    cases profile <;> simp [MetadataField.select, tuple]

private theorem name_read_eval (source : NameRead layout) :
    source.operand.prepareIn globals heap frame = withHeap heap (source.evalIn globals heap frame) := by
  cases source <;> rfl

private theorem prepared_argument_eval (argument : PreparedArgument layout) :
    argument.operand.evalWith Preparation.ordinary globals frame =
      argument.evalWith Preparation.ordinary globals frame := by
  funext heap
  cases argument with
  | name read => cases read <;> rfl
  | text _ | atom _ => rfl
  | nullaryCall callee =>
    cases h : callee.evalIn globals heap frame <;>
      simp [PreparedArgument.operand, Operand.evalWith, PreparedArgument.evalWith, evalPreparedCall, evalPreparedWith,
        prepareCall, prepareArguments, readHeap, Preparation.ordinary, h, withHeap]

private theorem prepared_arguments_eval (arguments : List (PreparedArgument layout)) :
    prepareArguments (Operand.evalWith Preparation.ordinary globals frame) (arguments.map PreparedArgument.operand) =
      prepareArguments (PreparedArgument.evalWith Preparation.ordinary globals frame) arguments := by
  induction arguments with
  | nil => rfl
  | cons first rest ih =>
    funext heap
    simp only [List.map_cons, prepareArguments, prepared_argument_eval, ih]

theorem eval_prepared_call (callee : NameRead layout) (arguments : List (PreparedArgument layout)) :
    evalPreparedCall Preparation.ordinary globals frame callee arguments heap =
      match evalCallIn globals heap frame callee.operand (arguments.map PreparedArgument.operand) with
      | .ok (saved, values) reached => invokePrepared Preparation.ordinary reached saved values globals
      | .error failure reached => .error failure reached := by
  have read : callee.operand.evalWith Preparation.ordinary globals frame =
      readHeap Preparation.ordinary (callee.evalIn globals · frame) :=
    funext fun _ => name_read_eval callee
  simp only [evalPreparedCall, evalPreparedWith, evalCallIn, evalCallWith]
  rw [read, prepared_arguments_eval]
  generalize prepareCall (readHeap Preparation.ordinary (callee.evalIn globals · frame))
    (prepareArguments (PreparedArgument.evalWith Preparation.ordinary globals frame) arguments) heap = inputs
  cases inputs with
  | error => rfl
  | ok saved _ => cases saved; rfl

private theorem eval_eq {operand : Operand layout} {result : EStateM.Result Failure Heap Value}
    (eval : EvaluatesIn globals frame heap operand result) : operand.prepareIn globals heap frame = result := by
  induction eval with
  | globalFound found => simp [Operand.prepareIn, Operand.evalWith, readHeap, Preparation.ordinary, NameRead.evalIn, found, withHeap]
  | globalMissing missing => simp [Operand.prepareIn, Operand.evalWith, readHeap, Preparation.ordinary, NameRead.evalIn, missing, withHeap]
  | binaryLeftError _ first =>
    simp only [Operand.prepareIn] at first
    simp [Operand.prepareIn, Operand.evalWith, bind, EStateM.bind, first]
  | binaryRightError _ _ first second =>
    simp only [Operand.prepareIn] at first second
    simp [Operand.prepareIn, Operand.evalWith, bind, EStateM.bind, first, second]
  | binaryValues _ _ first second =>
    simp only [Operand.prepareIn] at first second
    simp [Operand.prepareIn, Operand.evalWith, bind, EStateM.bind, first, second]
  | _ => rfl

private theorem eval_rule (operand : Operand layout) :
    EvaluatesIn globals frame heap operand (operand.prepareIn globals heap frame) := by
  induction operand generalizing heap with
  | readGlobal name =>
    cases found : heap.lookupGlobal globals name with
    | none => simpa [Operand.prepareIn, Operand.evalWith, readHeap, Preparation.ordinary, NameRead.evalIn, found, withHeap] using
        (EvaluatesIn.globalMissing (heap := heap) (frame := frame) found)
    | some value => simpa [Operand.prepareIn, Operand.evalWith, readHeap, Preparation.ordinary, NameRead.evalIn, found, withHeap] using
        (EvaluatesIn.globalFound (heap := heap) (frame := frame) found)
  | binaryInt op left right ihLeft ihRight =>
    have leftRule := ihLeft (heap := heap)
    simp only [Operand.prepareIn] at leftRule
    cases first : left.evalWith Preparation.ordinary globals frame heap with
    | error error reached =>
      rw [first] at leftRule
      simpa [Operand.prepareIn, Operand.evalWith, first, bind, EStateM.bind] using
        (EvaluatesIn.binaryLeftError (right := right) leftRule)
    | ok lhs reached =>
      have rightRule := ihRight (heap := reached)
      simp only [Operand.prepareIn] at rightRule
      rw [first] at leftRule
      cases second : right.evalWith Preparation.ordinary globals frame reached with
      | error error after =>
        rw [second] at rightRule
        simpa [Operand.prepareIn, Operand.evalWith, first, second, bind, EStateM.bind] using
          (EvaluatesIn.binaryRightError leftRule rightRule)
      | ok rhs after =>
        rw [second] at rightRule
        simpa [Operand.prepareIn, Operand.evalWith, first, second, bind, EStateM.bind] using
          (EvaluatesIn.binaryValues leftRule rightRule)
  | _ => constructor

private theorem evalArgumentsIn_cons (head : Operand layout) (tail : List (Operand layout)) :
    evalArgumentsIn globals heap frame (head :: tail) =
      match head.prepareIn globals heap frame with
      | .error failure reached => .error failure reached
      | .ok value reached =>
        match evalArgumentsIn globals reached frame tail with
        | .error failure after => .error failure after
        | .ok values after => .ok (value :: values) after := by
  simp only [evalArgumentsIn, prepareArguments, Operand.prepareIn]
  cases first : head.evalWith Preparation.ordinary globals frame heap with
  | error => simp
  | ok value reached =>
    cases rest : prepareArguments (Operand.evalWith Preparation.ordinary globals frame) tail reached <;>
      simp [rest]

private theorem arguments_eq {operands : List (Operand layout)} {result : EStateM.Result Failure Heap (List Value)}
    (eval : ArgumentsIn globals frame heap operands result) : evalArgumentsIn globals heap frame operands = result := by
  induction eval with
  | nil => rfl
  | headError head => simp [evalArgumentsIn_cons, eval_eq head]
  | tailError head _ tail | cons head _ tail => simp [evalArgumentsIn_cons, eval_eq head, tail]

private theorem arguments_rule (operands : List (Operand layout)) :
    ArgumentsIn globals frame heap operands (evalArgumentsIn globals heap frame operands) := by
  induction operands generalizing heap with
  | nil => exact .nil heap
  | cons head tail ih =>
    cases first : head.prepareIn globals heap frame with
    | error error reached =>
      simpa [evalArgumentsIn_cons, first] using
        (ArgumentsIn.headError (tail := tail) (first ▸ eval_rule head))
    | ok value reached =>
      cases remaining : evalArgumentsIn globals reached frame tail with
      | error error after =>
        simpa [evalArgumentsIn_cons, first, remaining] using
          (ArgumentsIn.tailError (first ▸ eval_rule head) (remaining ▸ ih (heap := reached)))
      | ok values after =>
        simpa [evalArgumentsIn_cons, first, remaining] using
          (ArgumentsIn.cons (first ▸ eval_rule head) (remaining ▸ ih (heap := reached)))

private theorem evalCallIn_eq (callee : Operand layout) (arguments : List (Operand layout)) :
    evalCallIn globals heap frame callee arguments =
      match callee.prepareIn globals heap frame with
      | .error failure reached => .error failure reached
      | .ok saved reached =>
        match evalArgumentsIn globals reached frame arguments with
        | .error failure after => .error failure after
        | .ok values after => .ok (saved, values) after := by
  simp only [evalCallIn, evalCallWith, prepareCall, Operand.prepareIn, evalArgumentsIn]
  cases first : callee.evalWith Preparation.ordinary globals frame heap with
  | error => simp
  | ok value reached =>
    cases rest : prepareArguments (Operand.evalWith Preparation.ordinary globals frame) arguments reached <;>
      simp [rest]

private theorem inputs_eq {callee : Operand layout} {arguments : List (Operand layout)}
    {result : EStateM.Result Failure Heap (Value × List Value)}
    (eval : InputsIn globals frame heap callee arguments result) :
    evalCallIn globals heap frame callee arguments = result := by
  cases eval with
  | calleeError callee => simp [evalCallIn_eq, eval_eq callee]
  | argumentError callee args | ok callee args => simp [evalCallIn_eq, eval_eq callee, arguments_eq args]

private theorem inputs_rule (callee : Operand layout) (arguments : List (Operand layout)) :
    InputsIn globals frame heap callee arguments (evalCallIn globals heap frame callee arguments) := by
  cases first : callee.prepareIn globals heap frame with
  | error error reached =>
    simpa [evalCallIn_eq, first] using
      (InputsIn.calleeError (arguments := arguments) (first ▸ eval_rule callee))
  | ok value reached =>
    cases rest : evalArgumentsIn globals reached frame arguments with
    | error error after =>
      simpa [evalCallIn_eq, first, rest] using
        (InputsIn.argumentError (first ▸ eval_rule callee) (rest ▸ arguments_rule arguments))
    | ok values after =>
      simpa [evalCallIn_eq, first, rest] using
        (InputsIn.ok (first ▸ eval_rule callee) (rest ▸ arguments_rule arguments))

variable {table : CodeTable} {args : List Value} {callee : Value} {failure : Dispatch.Failure}
  {caller : Call.Saved Continuation} {stack : Stack}

private theorem dispatch_not_native
    {active : Dispatch.Active Body Continuation}
    (entered : Dispatch.Dispatches table args heap caller stack callee active) :
    callee.nativeCallable? = none := by cases entered; rfl

private theorem reject_not_native (rejected : Rejects table args heap callee failure) :
    callee.nativeCallable? = none := by cases rejected <;> rfl

private theorem rejected_eq (rejected : Rejects table args heap callee failure) :
    Dispatch.dispatch table callee args heap caller stack = .error failure := by
  cases rejected with
  | nonCallableNone => rfl
  | nonCallable value => rfl
  | nonCallableBool value => rfl
  | nonCallableFloat value => rfl
  | nonCallableText _ | nonCallableLocalModule _ => rfl
  | nonCallableBytes _ | nonCallableClassMethod _ => rfl
  | nonCallableFunctionTuple _ _ => rfl
  | nonCallableDictionaryView _ | nonCallableStockSet _ | dictionaryViewData _ _ | stockSetData _ => rfl
  | nonCallableFlatListData _ _ | nonCallableNestedListData _ _ => rfl
  | nonCallableFlatList items | nonCallableUpdateSequence items | nonCallableExceptionTuple items | nonCallableTuple items | nonCallableTupleObject items | nonCallableDictionary items | dictionaryData items | namespaceDictionaryData items => rfl
  | collectedTuple | listPairTuple | assertionTuple | closureTuple | closureCell | closureTupleData => rfl
  | linkedInstanceData _ _ | nonCallableIterator _ | tupleIteratorData _ | nonCallableListIterator _ | listIteratorData _
  | rangeRef _ _ | rangeState _ _ | liveIterator _ | liveIteratorData _ => rfl
  | unsupportedCallable kind | nonCallableInstance value | nonCallableStockObject value => rfl
  | missing fn absent => simp [Dispatch.dispatch, Dispatch.resolve_missing absent]
  | mismatch fn entry found different => simp [Dispatch.dispatch, Dispatch.resolve_layout_mismatch found different]
  | binding found refused => simp [Dispatch.dispatch, Dispatch.resolve_iff.mpr found, refused]

private theorem rejected_rule (native : callee.nativeCallable? = none)
    (rejected : Dispatch.dispatch table callee args heap caller stack = .error failure) :
    Rejects table args heap callee failure := by
  cases callee with
  | none =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableNone
  | int value =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallable value
  | bool value =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableBool value
  | float64 value =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableFloat value
  | bytes value =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableBytes value
  | classMethod value =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableClassMethod value
  | localModule value =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableLocalModule value
  | text value =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableText value
  | tuple items =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableTuple items
  | dictionaryView identity =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableDictionaryView identity
  | stockSet identity =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableStockSet identity
  | dictionaryViewData kind receiver =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .dictionaryViewData kind receiver
  | stockSetData keys =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .stockSetData keys
  | flatList object =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableFlatList object
  | flatListData object contents =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableFlatListData object contents
  | nestedListData object contents =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableNestedListData object contents
  | updateSequence value =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableUpdateSequence value
  | exceptionTypeTuple classes =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableExceptionTuple classes
  | functionTuple first rest =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableFunctionTuple first rest
  | tupleObject object =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableTupleObject object
  | collectedTuple _ =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .collectedTuple
  | assertionTuple _ =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .assertionTuple
  | listPairTuple _ =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .listPairTuple
  | closureTuple identity =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .closureTuple identity
  | closureCell identity =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .closureCell identity
  | closureTupleData cells =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .closureTupleData cells
  | dictionary object =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableDictionary object
  | exceptionInstance value =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableInstance value
  | dictionaryData entries =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .dictionaryData entries
  | namespaceDictionaryData entries =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .namespaceDictionaryData entries
  | tupleIterator identity =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableIterator identity
  | tupleIteratorData items =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .tupleIteratorData items
  | listIterator identity =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableListIterator identity
  | listIteratorData cursor =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .listIteratorData cursor
  | rangeRef kind identity =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .rangeRef kind identity
  | rangeState kind cursor =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .rangeState kind cursor
  | liveIterator identity =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .liveIterator identity
  | liveIteratorData cursor =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .liveIteratorData cursor
  | linkedInstanceData instanceValue dictionary =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .linkedInstanceData instanceValue dictionary
  | generatorFunction _ | linkedClass _ | stockObjectClass | stockTypeClass | assertEqualHelper | assertIsHelper | assertIsNotHelper | assertTrueHelper | assertFalseHelper | assertFailHelper | stockHasattr | stockIsinstance | stockBuiltin _ | stockStrClass | stockBoolClass | stockListClass | stockDictClass | stockSetClass | assertInHelper | assertNotInHelper | stockIterator _ | boundIteratorNext _ | boundDictionary _ _ | assertRaisesHelper _ => simp [Value.nativeCallable?] at native
  | linkedInstance _ | boundMethod _ | classMethodAccess _ => simp [Value.nativeCallable?] at native
  | stockObject identity =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .nonCallableStockObject identity
  | exceptionClass kind =>
    simp [Dispatch.dispatch] at rejected
    subst failure
    exact .unsupportedCallable kind
  | function fn =>
    cases found : table fn.code.key with
    | none =>
      simp [Dispatch.dispatch, Dispatch.resolve_missing found] at rejected
      subst failure
      exact .missing fn found
    | some entry =>
      by_cases same : entry.layout = fn.code.layout
      · obtain ⟨actual, definition⟩ := entry
        change actual = fn.code.layout at same
        subst actual
        have member : Dispatch.Resolves table fn.code definition := found
        have resolved := Dispatch.resolve_iff.mpr member
        cases binding : Dispatch.bindDefinition fn definition args heap with
        | ok => simp [Dispatch.dispatch, resolved, binding] at rejected
        | error reason =>
          simp [Dispatch.dispatch, resolved, binding] at rejected
          subst failure
          exact .binding member binding
      · simp [Dispatch.dispatch, Dispatch.resolve_layout_mismatch found same] at rejected
        subst failure
        exact .mismatch fn entry found same

private theorem store_eq {destination : Slot layout} {value : Value} {body : Body layout}
    {transition : Transition} (stored : Stores heap frame destination value body stack transition) :
    resumeStore heap frame destination value body stack = transition := by
  cases stored with
  | ok written => simp [resumeStore, written]
  | error written => simp [resumeStore, written]

private theorem store_rule (destination : Slot layout) (value : Value) (body : Body layout) (stack : Stack) :
    Stores heap frame destination value body stack (resumeStore heap frame destination value body stack) := by
  cases written : frame.write heap destination value with
  | error error => simpa [resumeStore, written] using
      (Stores.error (body := body) (stack := stack) written)
  | ok environment =>
    obtain ⟨updated, frame'⟩ := environment
    simpa [resumeStore, written] using (Stores.ok (body := body) (stack := stack) written)

theorem advance_of_step {builder : Class.Builder} {source target : State} {label : Option Event}
    (step : StepWith table globals builder source label target) : advanceWith table globals builder source = some (label, target) := by
  cases step with
  | ret eval => simp [advanceWith, eval_eq eval]
  | retError eval => simp [advanceWith, eval_eq eval]
  | store eval wrote => simp [advanceWith, eval_eq eval, store_eq wrote]
  | storeError eval => simp [advanceWith, eval_eq eval]
  | storeGlobal eval => simp [advanceWith, eval_eq eval]
  | storeGlobalError eval => simp [advanceWith, eval_eq eval]
  | storeDictionary wrote => simp [advanceWith, store_eq wrote]
  | assertTrue eval holds => simp [advanceWith, eval_eq eval, holds]
  | assertFalse eval fails => simp [advanceWith, eval_eq eval, fails]
  | assertError eval => simp [advanceWith, eval_eq eval]
  | assertFreevarsTrue eval => simp [advanceWith, eval]
  | assertFreevarsFalse eval => simp [advanceWith, eval]
  | assertFreevarsError eval => simp [advanceWith, eval]
  | assertCellvarsTrue eval => simp [advanceWith, eval]
  | assertCellvarsFalse eval => simp [advanceWith, eval]
  | assertCellvarsError eval => simp [advanceWith, eval]
  | assertCodeNamesTrue eval => simp [advanceWith, eval]
  | assertCodeNamesFalse eval => simp [advanceWith, eval]
  | assertCodeNamesError eval => simp [advanceWith, eval]
  | tryExcept | tryFinally | tryCall | tryClass | defineClass | mutate => rfl
  | call evaluated entered =>
    have native := dispatch_not_native entered
    simp [advanceWith, invoke, inputs_eq evaluated, native, Dispatch.dispatch_iff.mpr entered]
  | @nativeCall _ _ _ _ _ _ _ _ _ native evaluated =>
    cases native <;> simp [advanceWith, invoke, inputs_eq evaluated, NativeCallable.value, Value.nativeCallable?]
  | callError evaluated => simp [advanceWith, invoke, inputs_eq evaluated]
  | rejected evaluated reject =>
    have native := reject_not_native reject
    simp [advanceWith, invoke, inputs_eq evaluated, native, rejected_eq reject]
  | complete heap result => rfl
  | resume heap caller stack result => rfl
  | receive destination wrote => simp [advanceWith, Executor.receive, destination, store_eq wrote]
  | receiveDiscard destination | receiveAssertEqual destination =>
    simp [advanceWith, Executor.receive, destination]
  | receiveReturn continuation => simp [advanceWith, Executor.receive, continuation]
  | receiveIntReturn destination | receiveInitializer destination | receiveIntNew destination | receiveProtected destination =>
    simp [advanceWith, Executor.receive, destination]
  | receiveError heap caller stack error => rfl

theorem step_of_advance {builder : Class.Builder} {source : State} {transition : Transition}
    (advanced : advanceWith table globals builder source = some transition) : StepWith table globals builder source transition.1 transition.2 := by
  cases source with
  | running heap frame body stack =>
    cases body with
    | ret operand =>
      cases evaluated : operand.prepareIn globals heap frame with
      | ok value reached =>
        simp only [advanceWith, evaluated, Option.some.injEq] at advanced
        subst transition
        exact .ret (evaluated ▸ eval_rule operand)
      | error error reached =>
        simp only [advanceWith, evaluated, Option.some.injEq] at advanced
        subst transition
        exact .retError (evaluated ▸ eval_rule operand)
    | store destination operand next =>
      cases evaluated : operand.prepareIn globals heap frame with
      | ok value reached =>
        simp only [advanceWith, evaluated, Option.some.injEq] at advanced
        subst transition
        exact .store (evaluated ▸ eval_rule operand) (store_rule destination value next stack)
      | error error reached =>
        simp only [advanceWith, evaluated, Option.some.injEq] at advanced
        subst transition
        exact .storeError (evaluated ▸ eval_rule operand)
    | storeGlobal name operand next =>
      cases tested : operand.prepareIn globals heap frame with
      | ok value reached =>
        simp only [advanceWith, tested, Option.some.injEq] at advanced
        subst transition
        exact .storeGlobal (tested ▸ eval_rule operand)
      | error error reached =>
        simp only [advanceWith, tested, Option.some.injEq] at advanced
        subst transition
        exact .storeGlobalError (tested ▸ eval_rule operand)
    | storeDictionary destination entries next =>
      simp only [advanceWith, Option.some.injEq] at advanced
      subst transition
      exact .storeDictionary (store_rule (.local destination) _ next stack)
    | assert test next =>
      cases evaluated : test.prepareIn globals heap frame with
      | error error reached =>
        simp only [advanceWith, evaluated, Option.some.injEq] at advanced
        subst transition
        exact .assertError (evaluated ▸ eval_rule test)
      | ok value reached =>
        cases truth : value.truth reached with
        | false =>
          simp [advanceWith, evaluated, truth] at advanced
          subst transition
          exact .assertFalse (evaluated ▸ eval_rule test) truth
        | true =>
          simp [advanceWith, evaluated, truth] at advanced
          subst transition
          exact .assertTrue (evaluated ▸ eval_rule test) truth
    | assertFreevars test next =>
      cases evaluated : test.evalIn table globals heap frame with
      | error error =>
        simp [advanceWith, evaluated] at advanced
        subst transition
        exact .assertFreevarsError evaluated
      | ok holds =>
        cases holds <;> simp [advanceWith, evaluated] at advanced <;> subst transition
        · exact .assertFreevarsFalse evaluated
        · exact .assertFreevarsTrue evaluated
    | assertCellvars test next =>
      cases evaluated : test.evalIn table globals heap frame with
      | error error =>
        simp [advanceWith, evaluated] at advanced
        subst transition
        exact .assertCellvarsError evaluated
      | ok holds =>
        cases holds <;> simp [advanceWith, evaluated] at advanced <;> subst transition
        · exact .assertCellvarsFalse evaluated
        · exact .assertCellvarsTrue evaluated
    | assertCodeNames test next =>
      cases evaluated : test.evalIn table globals heap frame with
      | error error =>
        simp [advanceWith, evaluated] at advanced
        subst transition
        exact .assertCodeNamesError evaluated
      | ok holds =>
        cases holds <;> simp [advanceWith, evaluated] at advanced <;> subst transition
        · exact .assertCodeNamesFalse evaluated
        · exact .assertCodeNamesTrue evaluated
    | defineClass destination plan next =>
      simp only [advanceWith, Option.some.injEq] at advanced
      subst transition
      exact StepWith.defineClass
    | mutate mutation next =>
      simp only [advanceWith, Option.some.injEq] at advanced
      subst transition
      exact StepWith.mutate
    | tryExcept plan next =>
      simp only [advanceWith, Option.some.injEq] at advanced
      subst transition
      exact StepWith.tryExcept
    | tryFinally cursor next =>
      simp only [advanceWith, Option.some.injEq] at advanced
      subst transition
      exact StepWith.tryFinally
    | tryClass destination classPlan plan next =>
      simp only [advanceWith, Option.some.injEq] at advanced
      subst transition
      exact StepWith.tryClass
    | tryCall callee plan next =>
      simp only [advanceWith, Option.some.injEq] at advanced
      subst transition
      exact StepWith.tryCall
    | invoke callee arguments continuation =>
      cases evaluated : evalCallIn globals heap frame callee arguments with
      | error error reached =>
        simp only [advanceWith, invoke, evaluated, Option.some.injEq] at advanced
        subst transition
        exact .callError (evaluated ▸ inputs_rule callee arguments)
      | ok inputs reached =>
        obtain ⟨value, values⟩ := inputs
        cases native : value.nativeCallable? with
        | some call =>
          have same : value = call.value := by
            cases call <;> cases value <;> simp_all [Value.nativeCallable?, NativeCallable.value]
          subst value
          simp only [advanceWith, invoke, evaluated, native, Option.some.injEq] at advanced
          subst transition
          exact .nativeCall (evaluated ▸ inputs_rule callee arguments)
        | none =>
          cases dispatched : Dispatch.dispatch table value values reached ⟨_, frame, continuation⟩ stack with
          | error failure =>
            simp only [advanceWith, invoke, evaluated, native, dispatched, Option.some.injEq] at advanced
            subst transition
            exact .rejected (evaluated ▸ inputs_rule callee arguments) (rejected_rule native dispatched)
          | ok active =>
            simp only [advanceWith, invoke, evaluated, native, dispatched, Option.some.injEq] at advanced
            subst transition
            exact .call (evaluated ▸ inputs_rule callee arguments) (Dispatch.dispatch_iff.mp dispatched)
  | delivering heap stack result =>
    cases stack with
    | nil =>
      simp only [advanceWith, Call.finish, Option.some.injEq] at advanced
      subst transition
      exact .complete heap result
    | cons caller older =>
      simp only [advanceWith, Call.finish, Option.some.injEq] at advanced
      subst transition
      exact .resume heap caller older result
  | receiving heap caller stack result =>
    cases result with
    | ok value =>
      cases continuation : caller.continuation with
      | none =>
        simp only [advanceWith, Executor.receive, continuation, Option.some.injEq] at advanced
        subst transition
        exact .receiveReturn continuation
      | some resume =>
        obtain ⟨destination, body⟩ := resume
        cases destination with
        | store slot =>
          simp only [advanceWith, Executor.receive, continuation, Option.some.injEq] at advanced
          subst transition
          exact .receive continuation (store_rule slot value body stack)
        | discard =>
          simp only [advanceWith, Executor.receive, continuation, Option.some.injEq] at advanced
          subst transition
          exact .receiveDiscard continuation
        | assertEqual expected =>
          simp only [advanceWith, Executor.receive, continuation, Option.some.injEq] at advanced
          rw [← advanced]
          exact .receiveAssertEqual continuation
        | intReturn operator stage =>
          simp only [advanceWith, Option.some.injEq] at advanced
          subst transition
          exact .receiveIntReturn continuation
        | initializer instanceValue destination =>
          simp only [advanceWith, Executor.receive, continuation, Option.some.injEq] at advanced
          subst transition
          exact .receiveInitializer continuation
        | intNew destination =>
          simp only [advanceWith, Executor.receive, continuation, Option.some.injEq] at advanced
          subst transition
          exact .receiveIntNew continuation
        | protectedCall plan =>
          simp only [advanceWith, Executor.receive, continuation, Option.some.injEq] at advanced
          subst transition
          exact .receiveProtected continuation
    | error error =>
      simp only [advanceWith, Option.some.injEq] at advanced
      subst transition
      exact .receiveError heap caller stack error
  | finished heap result => simp [advanceWith] at advanced
  | faulted heap stack fault => simp [advanceWith] at advanced

theorem run_path (table : CodeTable) (globals : GlobalLookup) (builder : Class.Builder) (fuel : Nat) (source : State) :
    (labelledWith table globals builder).Path source (runPrefixWith table globals builder fuel source).1 (runPrefixWith table globals builder fuel source).2 := by
  induction fuel generalizing source with
  | zero => exact .nil source
  | succ fuel ih =>
    cases selected : advanceWith table globals builder source with
    | none => simpa [runPrefixWith, selected] using (Semantics.Operational.Labelled.Path.nil (sem := labelledWith table globals builder) source)
    | some edge =>
      obtain ⟨label, target⟩ := edge
      have stepped := step_of_advance selected
      cases label with
      | none =>
        simpa [runPrefixWith, selected] using
          ((.silent stepped (ih target)) : (labelledWith table globals builder).Path source
            (runPrefixWith table globals builder fuel target).1 (runPrefixWith table globals builder fuel target).2)
      | some event =>
        simpa [runPrefixWith, selected] using
          ((.visible stepped (ih target)) : (labelledWith table globals builder).Path source
            (event :: (runPrefixWith table globals builder fuel target).1) (runPrefixWith table globals builder fuel target).2)

end Silmaril.Proofs.Languages.Python.Core.Closure.Executor
