module

public import Silmaril.Languages.Python.Core.Closure.Executor.ClassStatement.Defs
public import Silmaril.Languages.Python.Core.Closure.Finite.Dispatch.Defs

/-! # Finite presentation of the positional closure executor -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.Finite.Executor

open Closure.Executor (Continuation Event Fault GlobalLookup MetadataFailure MetadataField Operand Stack
  advanceIteratorWith applyIteratorAction finishIterationStep prepareLinkedIteration)

abbrev CodeRows := Dispatch.CodeRows Closure.Executor.Body

/-- The stack and all typed control payloads are carried verbatim. Only
the heap and the fixed code table have association-list presentations. -/
inductive State where
  | running {layout : Layout} (environment : Snapshot layout) (body : Closure.Executor.Body layout) (stack : Stack)
  | delivering (heap : HeapTable) (stack : Stack) (result : Result)
  | receiving (heap : HeapTable) (caller : Call.Saved Closure.Executor.Continuation) (stack : Stack)
      (result : Result)
  | finished (heap : HeapTable) (result : Result)
  | faulted (heap : HeapTable) (stack : Stack) (fault : Fault)

def State.project : State → Closure.Executor.State
  | .running environment body stack => .running environment.heap.project environment.frame body stack
  | .delivering heap stack result => .delivering heap.project stack result
  | .receiving heap caller stack result => .receiving heap.project caller stack result
  | .finished heap result => .finished heap.project result
  | .faulted heap stack fault => .faulted heap.project stack fault

def State.completion? : State → Option Result
  | .finished _ result => some result
  | _ => none

abbrev Transition := Option Event × State

def Transition.project (next : Transition) : Closure.Executor.Transition := (next.1, next.2.project)

def fault (heap : HeapTable) (stack : Stack) (error : Fault) : Transition :=
  (some (.fault error), .faulted heap stack error)

def fail (heap : HeapTable) (stack : Stack) : Failure → Transition
  | .defined error => (none, .delivering heap stack (.error error))
  | .danglingCell identity => fault heap stack (.danglingCell identity)
  | .unsupportedTupleElement => fault heap stack .unsupportedTupleElement
  | .unsupportedFloatOperand => fault heap stack .unsupportedFloatOperand
  | .unsupportedDictionaryOperand => fault heap stack .unsupportedDictionaryOperand
  | .unsupportedStockClassReceiver => fault heap stack .unsupportedStockClassReceiver
  | .unsupportedClosureReceiver => fault heap stack .unsupportedClosureReceiver
  | .invalidClosureTuple => fault heap stack .invalidClosureTuple
  | .unsupportedEqualityOperands => fault heap stack .unsupportedEqualityOperands
  | .unsupportedStockComparisonOperands => fault heap stack .unsupportedStockComparisonOperands
  | .unsupportedAugmentedAssignment => fault heap stack .unsupportedAugmentedAssignment
  | .unsupportedPreparedCall => fault heap stack .unsupportedPreparedCall
  | .unsupportedExceptionContext => fault heap stack .unsupportedExceptionContext
  | .unsupportedHandlerFilter => fault heap stack .unsupportedHandlerFilter
  | .unsupportedStockAttributeStore => fault heap stack .unsupportedStockAttributeStore
  | .unsupportedAssertionMessage => fault heap stack .unsupportedAssertionMessage
  | .unsupportedCallable => fault heap stack .unsupportedCallable
  | .unsupportedClass => fault heap stack .unsupportedClass

def failDispatch (heap : HeapTable) (stack : Stack) : Closure.Dispatch.Failure → Transition
  | .call error => fail heap stack error
  | .missingCode key => fault heap stack (.missingCode key)
  | .layoutMismatch expected actual => fault heap stack (.layoutMismatch expected actual)

def failMetadata (field : MetadataField) (heap : HeapTable) (stack : Stack) : MetadataFailure → Transition
  | .read failure => fail heap stack failure
  | .code failure => failDispatch heap stack failure
  | .unprofiled ref => fault heap stack (field.unprofiledFault ref)
  | .wrongCodeNamesProfile ref actual => fault heap stack (.wrongCodeNamesProfile ref actual)
  | .nonFunction => fault heap stack field.nonFunctionFault

abbrev failFreevars := failMetadata .freevars

def resumeStore {layout : Layout} (source : Snapshot layout) (destination : Slot layout)
    (value : Value) (body : Closure.Executor.Body layout) (stack : Stack) : Transition :=
  match source.write destination value with
  | .ok updated => (none, .running updated body stack)
  | .error error => fail source.heap stack error

def enter (active : Dispatch.Active Closure.Executor.Body Closure.Executor.Continuation) : State :=
  .running active.environment active.definition.body active.stack

def preparation : Closure.Executor.Preparation HeapTable where
  project := HeapTable.project
  allocate heap value := (heap.reserve 1).bind ⟨heap.next⟩ value (Nat.lt_succ_self heap.next)
  reserveEmpty heap := heap.reserve 1
  write := HeapTable.write
  callStockObject heap
    | 0 =>
      let identity : CellId := ⟨heap.next⟩
      let value := Value.stockObject identity
      let reached := (heap.reserve 1).bind identity value (Nat.lt_succ_self heap.next)
      .ok value reached
    | count + 1 => .error (.defined (.positionalArity 0 (count + 1))) heap

def callStockObject (heap : HeapTable) (caller : Call.Saved Closure.Executor.Continuation)
    (stack : Stack) (arity : Nat) : Transition :=
  match preparation.callStockObject heap arity with
  | .ok value reached => (none, .receiving reached caller stack (.ok value))
  | .error error reached => fail reached stack error

def invokeNative (rows : CodeRows) (heap : HeapTable) (caller : Call.Saved Closure.Executor.Continuation)
    (stack : Stack) (arguments : List Value) (native : NativeCallable)
    (globals : GlobalLookup := fun _ => none) : Transition :=
  match native with
  | .stockObject => callStockObject heap caller stack arguments.length
  | .linkedClass definition =>
    match Closure.Executor.prepareIntNew rows.project heap.project definition arguments.length with
    | .error failure => fail heap stack failure
    | .ok (some fn) =>
      let callee := Value.function fn
      match Dispatch.dispatch rows callee (.linkedClass definition :: arguments) heap
          (Closure.Executor.intNewCaller caller) stack with
      | .ok active => (some (.enter callee), enter active)
      | .error failure => failDispatch heap stack failure
    | .ok none =>
      match Closure.Executor.prepareLinkedClass preparation heap definition arguments.length true with
      | .error failure reached => fail reached stack failure
      | .ok (instanceValue, none) reached =>
        (none, .receiving reached caller stack (.ok (.linkedInstance instanceValue)))
      | .ok (instanceValue, some fn) reached =>
        let callee := Value.function fn
        match Dispatch.dispatch rows callee (.linkedInstance instanceValue :: arguments) reached
            (Closure.Executor.initializerCaller caller instanceValue) stack with
        | .ok active => (some (.enter callee), enter active)
        | .error failure => failDispatch reached stack failure
  | .linkedInstance instanceValue =>
    match Class.instanceCall heap.project instanceValue with
    | .error failure => fail heap stack failure
    | .ok fn =>
      let callee := Value.function fn
      match Dispatch.dispatch rows callee (.linkedInstance instanceValue :: arguments) heap caller stack with
      | .ok active => (some (.enter callee), enter active)
      | .error failure => failDispatch heap stack failure
  | .classMethodAccess (.bound method) =>
    match ClassMethod.prepareBound heap.project method arguments with
    | .error failure => fail heap stack failure
    | .ok (fn, owner) =>
      let callee := Value.function fn
      match Dispatch.dispatch rows callee [owner] heap caller stack with
      | .ok active => (some (.enter callee), enter active)
      | .error failure => failDispatch heap stack failure
  | .boundMethod method =>
    match Class.instanceParts heap.project method.receiver with
    | .error failure => fail heap stack failure
    | .ok _ =>
      let callee := Value.function method.function
      match Dispatch.dispatch rows callee (.linkedInstance method.receiver :: arguments) heap caller stack with
      | .ok active => (some (.enter callee), enter active)
      | .error failure => failDispatch heap stack failure
  | native =>
    match Closure.Executor.invokeImmediate preparation heap arguments native globals rows.project with
    | .ok value reached => (none, .receiving reached caller stack (.ok value))
    | .error error reached => fail reached stack error

def receiveInitializer (heap : HeapTable) (caller : Call.Saved Closure.Executor.Continuation) (stack : Stack)
    (instanceValue : LinkedInstance) (destination : Option (Closure.Executor.Destination caller.layout))
    (body : Closure.Executor.Body caller.layout) (value : Value) : Transition :=
  match Class.finishInitializer heap.project instanceValue value with
  | .ok result => (none, .receiving heap (Closure.Executor.afterInitializerCaller caller destination body) stack (.ok result))
  | .error failure => fail heap stack failure

def tryOperations {layout : Layout} (globals : GlobalLookup) :
    Try.Operations layout (Snapshot layout) (Closure.Executor.Operand layout) (Closure.Executor.NameRead layout) where
  eval environment operand :=
    Try.mapReached (fun heap => { environment with heap })
      (operand.evalWith preparation globals environment.frame environment.heap)
  readName environment name := name.evalIn globals environment.heap.project environment.frame
  heap environment := environment.heap.project
  write environment slot value := environment.write slot value
  acquireIteration environment input :=
    Try.mapReached (fun heap => { environment with heap })
      (applyIteratorAction preparation environment.heap (prepareLinkedIteration environment.heap.project input))
  nextIteration environment iterator :=
    Try.mapReached (fun heap => { environment with heap }) (finishIterationStep
      (advanceIteratorWith preparation globals environment.heap iterator))

def afterTry {layout : Layout} (outcome : Try.Outcome (Snapshot layout))
    (next : Closure.Executor.Body layout) (stack : Stack) : Transition :=
  match outcome.completion with
  | .ok () => (none, .running outcome.reached next stack)
  | .error failure => fail outcome.reached.heap stack failure

def finallyStep {layout : Layout} (globals : GlobalLookup) (source : Snapshot layout)
    (cursor : Try.Finally.Cursor layout (Operand layout)) (next : Closure.Executor.Body layout)
    (stack : Stack) : Transition :=
  let write := fun (environment : Snapshot layout) name value => { environment with heap := environment.heap.writeGlobal name value }
  match Try.Finally.advance (tryOperations globals) write source cursor with
  | .ok (.inr progress) reached => (none, .running reached (.tryFinally progress next) stack)
  | .ok (.inl none) reached => (none, .running reached next stack)
  | .ok (.inl (some value)) reached => (none, .delivering reached.heap stack (.ok value))
  | .error failure reached => fail reached.heap stack failure

/-- The operand selectors run on the projected lookup. Store updates and
call entry use the finite heap operations and code table. -/
def invoke {layout : Layout} (rows : CodeRows) (globals : GlobalLookup) (source : Snapshot layout)
    (callee : Operand layout) (arguments : List (Operand layout)) (continuation : Continuation layout)
    (stack : Stack) : Transition :=
  match Closure.Executor.evalCallWith preparation globals source.frame callee arguments source.heap with
  | .error error reached => fail reached stack error
  | .ok (value, values) reached =>
    let caller := ⟨_, source.frame, continuation⟩
    match value.nativeCallable? with
    | some native => invokeNative rows reached caller stack values native globals
    | none =>
      match Dispatch.dispatch rows value values reached caller stack with
      | .ok active => (some (.enter value), enter active)
      | .error error => failDispatch reached stack error

def resumeCall (globals : GlobalLookup) (heap : HeapTable) (caller : Call.Saved Continuation)
    (stack : Stack) (result : Except RuntimeError Value) : Transition :=
  match caller.continuation with
  | some (.protectedCall plan, next) =>
    afterTry (Try.afterCall (tryOperations globals) ⟨heap, caller.frame⟩ plan result) next stack
  | continuation =>
    match result with
    | .error error => (none, .delivering heap stack (.error error))
    | .ok value =>
      match continuation with
      | some (.store slot, body) => resumeStore ⟨heap, caller.frame⟩ slot value body stack
      | some (.discard, body) => (none, .running ⟨heap, caller.frame⟩ body stack)
      | some (.assertEqual expected, body) =>
        (none, .running ⟨heap, caller.frame⟩ (body.checkReturnedEquality value expected) stack)
      | some (.intReturn operator stage, _) =>
        match Closure.Executor.resumeIntReturn operator stage value with
        | .ok (.inl next) => (none, .running ⟨heap, caller.frame⟩ next stack)
        | .ok (.inr returned) => (none, .delivering heap stack (.ok returned))
        | .error failure => fail heap stack failure
      | some (.initializer instanceValue destination, body) =>
        receiveInitializer heap caller stack instanceValue destination body value
      | some (.intNew destination, body) =>
        match Closure.Executor.finishIntNew value with
        | .ok returned => (none, .receiving heap (Closure.Executor.afterInitializerCaller caller destination body) stack (.ok returned))
        | .error failure => fail heap stack failure
      | some (.protectedCall _, _) | none => (none, .delivering heap stack (.ok value))

def advanceWith (rows : CodeRows) (globals : GlobalLookup) (builder : Class.Builder) : State → Option Transition
  | .running source (.ret operand) stack =>
    some <| match operand.evalWith preparation globals source.frame source.heap with
    | .ok value reached => (none, .delivering reached stack (.ok value))
    | .error error reached => fail reached stack error
  | .running source (.store destination operand next) stack =>
    some <| match operand.evalWith preparation globals source.frame source.heap with
    | .ok value reached => resumeStore { source with heap := reached } destination value next stack
    | .error error reached => fail reached stack error
  | .running source (.storeGlobal name operand next) stack =>
    some <| match operand.evalWith preparation globals source.frame source.heap with
    | .ok value reached => (none, .running { source with heap := reached.writeGlobal name value } next stack)
    | .error error reached => fail reached stack error
  | .running source (.storeDictionary destination entries next) stack =>
    let address := source.heap.next
    let heap := (source.heap.reserve 1).bind ⟨address⟩
      (.dictionaryData (Core.Module.Dictionary.build entries)) (Nat.lt_succ_self address)
    some (resumeStore { source with heap } (.local destination) (.dictionary ⟨address⟩) next stack)
  | .running source (.assert test next) stack =>
    some <| match test.evalWith preparation globals source.frame source.heap with
    | .ok value reached =>
      if value.truth reached.project then (none, .running { source with heap := reached } next stack)
      else (none, .delivering reached stack (.error .assertionError))
    | .error error reached => fail reached stack error
  | .running source (.assertFreevars test next) stack =>
    some <| match test.evalIn rows.project globals source.heap.project source.frame with
    | .ok true => (none, .running source next stack)
    | .ok false => (none, .delivering source.heap stack (.error .assertionError))
    | .error error => failFreevars source.heap stack error
  | .running source (.assertCellvars test next) stack =>
    some <| match test.evalIn rows.project globals source.heap.project source.frame with
    | .ok true => (none, .running source next stack)
    | .ok false => (none, .delivering source.heap stack (.error .assertionError))
    | .error error => failMetadata .cellvars source.heap stack error
  | .running source (.assertCodeNames test next) stack =>
    some <| match test.evalIn rows.project globals source.heap.project source.frame with
    | .ok true => (none, .running source next stack)
    | .ok false => (none, .delivering source.heap stack (.error .assertionError))
    | .error error => failMetadata .codeNames source.heap stack error
  | .running source (.defineClass destination plan next) stack =>
    some <| match Closure.Executor.evalClassWith preparation globals builder source.frame plan source.heap with
    | .ok value reached => resumeStore { source with heap := reached } destination value next stack
    | .error failure reached => fail reached stack failure
  | .running source (.mutate mutation next) stack =>
    some <| match Closure.Executor.evalMutationWith preparation globals source.frame mutation source.heap with
    | .ok _ reached => (none, .running { source with heap := reached } next stack)
    | .error failure reached => fail reached stack failure
  | .running source (.tryExcept plan next) stack =>
    some (afterTry (Try.run (tryOperations globals) source plan) next stack)
  | .running source (.tryFinally cursor next) stack =>
    some (finallyStep globals source cursor next stack)
  | .running source (.tryClass destination classPlan plan next) stack =>
    let result := Try.mapReached (fun reached => { source with heap := reached })
      (Closure.Executor.evalFixedClassWith preparation globals builder source.frame classPlan source.heap)
    some (afterTry (Try.afterStore (tryOperations globals) (.local destination) plan result) next stack)
  | .running source (.tryCall callee plan next) stack =>
    some (invoke rows globals source callee [] none (Closure.Executor.protectedCaller source.frame plan next :: stack))
  | .running source (.invoke callee arguments continuation) stack =>
    some (invoke rows globals source callee arguments continuation stack)
  | .delivering heap stack result =>
    let exit := Dispatch.finish heap stack result
    some <| match exit.delivery with
    | .terminal observed => (some (.complete observed), .finished exit.heap observed)
    | .resume caller observed => (some (.resume observed), .receiving exit.heap caller exit.stack observed)
  | .receiving heap caller stack result => some (resumeCall globals heap caller stack result)
  | .finished .. | .faulted .. => none

abbrev advanceIn (rows : CodeRows) (globals : GlobalLookup) := advanceWith rows globals .missing

def runPrefixWith (rows : CodeRows) (globals : GlobalLookup) (builder : Class.Builder) : Nat → State → List Event × State
  | 0, source => ([], source)
  | fuel + 1, source =>
    match advanceWith rows globals builder source with
    | none => ([], source)
    | some (label, target) =>
      let (log, residual) := runPrefixWith rows globals builder fuel target
      (label.toList ++ log, residual)

def runClassPrepare {layout : Layout} (rows : CodeRows) (globals : GlobalLookup) (builder : Class.Builder)
    (frame : Frame layout) (header : Closure.Executor.ClassPrepare.Header layout) (fuel : Nat) (heap : HeapTable) :
    List Event × Closure.Executor.ClassPrepare.Outcome :=
  match header.prepareWith preparation rows.project globals builder frame heap with
  | .error failure reached => ([], .failed reached.project failure)
  | .ok invocation reached =>
    let (events, after) := runPrefixWith rows globals builder fuel
      (.running ⟨reached, frame⟩ (invocation.body layout) [])
    Closure.Executor.ClassPrepare.settle invocation (events, after.project)

def runClassNew {layout : Layout} (rows : CodeRows) (globals : GlobalLookup) (frame : Frame layout)
    (input : Closure.Executor.ClassNew.Input) (fuel : Nat) (heap : HeapTable) :
    List Event × Closure.Executor.ClassNew.Outcome :=
  match input.prepareWith preparation rows.project heap with
  | .error failure reached => ([], .failed reached.project failure)
  | .ok invocation reached =>
    let (events, after) := runPrefixWith rows globals .stock fuel
      (.running ⟨reached, frame⟩ (invocation.body layout) [])
    Closure.Executor.ClassNew.settle input (events, after.project)

def runClassInit {layout : Layout} (rows : CodeRows) (globals : GlobalLookup) (frame : Frame layout)
    (input : Closure.Executor.ClassNew.Input) (receiver : Value) (fuel : Nat) (heap : HeapTable) :
    List Event × Closure.Executor.ClassInit.Outcome :=
  match Closure.Executor.ClassInit.prepareWith preparation rows.project input receiver heap with
  | .error failure reached => ([], .failed reached.project failure)
  | .ok none reached => ([], .completed reached.project receiver .skippedForeign)
  | .ok (some invocation) reached =>
    let (events, after) := runPrefixWith rows globals .stock fuel
      (.running ⟨reached, frame⟩ (invocation.body layout) [])
    Closure.Executor.ClassInit.settle receiver (events, after.project)

def settleClassHook (phase : Closure.Executor.ClassStatement.Phase) : State →
    EStateM.Result Closure.Executor.ClassStatement.Stop HeapTable Value
  | .finished heap (.ok value) => .ok value heap
  | .finished heap (.error error) => .error (.rejected phase (.defined error)) heap
  | .faulted heap _ fault => .error (.fault phase fault) heap
  | .running reached .. => .error (.fuel phase) reached.heap
  | .delivering heap .. | .receiving heap .. => .error (.fuel phase) heap

def invokeClassHook (rows : CodeRows) (globals : GlobalLookup) : Closure.Executor.ClassStatement.Invoke HeapTable :=
  fun phase fuel heap body =>
    let (events, state) := runPrefixWith rows globals .stock fuel
      (.running ⟨heap, Closure.Executor.ClassStatement.frame⟩ body [])
    (events, settleClassHook phase state)

def runClassStatement (rows : CodeRows) (globals : GlobalLookup) (builder : Class.Builder)
    (plan : Closure.Executor.ClassStatement.Plan) (fuel : Nat) (heap : HeapTable) :
    Closure.Executor.ClassStatement.Reached HeapTable Value :=
  Closure.Executor.ClassStatement.runWith preparation (invokeClassHook rows globals) rows.project globals builder plan fuel heap

abbrev runPrefixIn (rows : CodeRows) (globals : GlobalLookup) := runPrefixWith rows globals .missing

def presentedIn (rows : CodeRows) (globals : GlobalLookup) : Cslib.LTS State (Option Event) :=
  ⟨fun source label target => advanceIn rows globals source = some (label, target)⟩

def semanticIn (table : Closure.Executor.CodeTable) (globals : GlobalLookup) :
    Cslib.LTS Closure.Executor.State (Option Event) :=
  ⟨Closure.Executor.StepIn table globals⟩

abbrev advance (rows : CodeRows) := advanceIn rows Closure.Executor.emptyGlobals
abbrev runPrefix (rows : CodeRows) := runPrefixIn rows Closure.Executor.emptyGlobals
abbrev presented (rows : CodeRows) := presentedIn rows Closure.Executor.emptyGlobals
abbrev semantic (table : Closure.Executor.CodeTable) := semanticIn table Closure.Executor.emptyGlobals

end Silmaril.Languages.Python.Core.Closure.Finite.Executor
