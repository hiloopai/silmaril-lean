module

import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Thms
import Silmaril.Languages.Python.Core.Closure.Executor.Thms
meta import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs
meta import Silmaril.Languages.Python.Core.Closure.Finite.Dispatch.Defs
meta import Silmaril.Languages.Python.Core.Closure.Finite.Defs
meta import Silmaril.Languages.Python.Core.Closure.Executor.Defs
meta import Silmaril.Languages.Python.Core.Closure.Dispatch.Defs
meta import Silmaril.Languages.Python.Core.Closure.Call.Defs
meta import Silmaril.Languages.Python.Core.Closure.Defs
meta import Mathlib.Data.List.AList

namespace Silmaril.Languages.Python.Core.Closure.Finite.Executor

private abbrev callerLayout : Layout := ⟨1, 1, 0⟩
private abbrev calleeLayout : Layout := ⟨2, 0, 1⟩
private def output : Slot callerLayout := .local 0
private def rest : Closure.Executor.Body callerLayout := .ret (.read output)
private def heap : HeapTable := HeapTable.empty.reserve 1
private def frame : Frame callerLayout :=
  ⟨fun _ => none, fun _ => ⟨0⟩, Fin.elim0⟩
private def caller : Call.Saved Closure.Executor.Continuation :=
  ⟨callerLayout, frame, some (.store output, rest)⟩
private abbrev olderLayout : Layout := ⟨1, 0, 0⟩
private def older : Call.Saved Closure.Executor.Continuation :=
  ⟨olderLayout, ⟨fun _ => none, Fin.elim0, Fin.elim0⟩, some (.store (.local 0), .ret (.read (.local 0)))⟩
private def ref : CodeRef := ⟨17, calleeLayout⟩

private def code (result : Closure.Executor.Operand calleeLayout) : CodeRows :=
  (∅ : CodeRows).insert ref.key
    ⟨calleeLayout, {
      parameters := ⟨[.local 0], by decide⟩
      body := .store (.capture 0) (.read (.local 0)) (.ret result) }⟩

private def start : State :=
  .running ⟨heap, frame⟩ (.call output (.closure ref (fun _ => .owned 0)) [.literal (.int 7)] rest) [older]

#guard
  match runPrefix (code (.read (.capture 0))) 12 start with
  | ([.enter _, .resume (.ok (.int 7)), .resume (.ok (.int 7)), .complete (.ok (.int 7))],
      .finished residual (.ok (.int 7))) =>
      match residual.rows.lookup 0 with
      | some (.int 7) => true
      | _ => false
  | _ => false

#guard
  match runPrefix (code (.read (.local 1))) 12 start with
  | ([.enter _, .resume (.error (.unboundLocal 1)), .resume (.error (.unboundLocal 1)),
        .complete (.error (.unboundLocal 1))], .finished residual (.error (.unboundLocal 1))) =>
      match residual.rows.lookup 0 with
      | some (.int 7) => true
      | _ => false
  | _ => false

private def withClosureTuple : HeapTable := (heap.reserve 1).bind ⟨1⟩ (.closureTupleData [⟨0⟩]) (by decide)

example : advance (∅ : CodeRows) start =
    some (some (.fault (.missingCode 17)), .faulted withClosureTuple [older] (.missingCode 17)) := rfl

private def readCreatedTuple : State :=
  .running ⟨heap, frame⟩ (.store output (.closure ref (fun _ => .owned 0))
    (.ret (.readAttribute (.slot output) "__closure__"))) []

-- The capture is unbound, but the created tuple is live and reading it is pure.
#guard match runPrefix (∅ : CodeRows) 4 readCreatedTuple with
  | ([.complete (.ok (.closureTuple tuple))], .finished reached (.ok (.closureTuple saved))) =>
    tuple == ⟨1⟩ && saved == tuple && reached.next == 2 &&
      reached.project.closureCells? tuple == some [⟨0⟩] &&
      match reached.project.lookup ⟨0⟩ with | some none => true | _ => false
  | _ => false

example : (runPrefix (∅ : CodeRows) 4 readCreatedTuple).2.project =
    (Closure.Executor.runPrefix (∅ : CodeRows).project 4 readCreatedTuple.project).2 :=
  congrArg Prod.snd (runPrefix_project ∅ 4 readCreatedTuple)

-- A capture vector by itself is not evidence of an installed tuple.
#guard match Closure.Executor.readFunctionClosure heap.project (.function (frame.closure ref (fun _ => .owned 0))) with
  | .error .invalidClosureTuple => true
  | _ => false

-- A dangling capture cannot be made live by allocating into its address.
#guard match runPrefix (∅ : CodeRows) 4
    (.running ⟨HeapTable.empty, frame⟩ (.ret (.closure ref (fun _ => .owned 0))) []) with
  | (_, .faulted reached [] .invalidClosureTuple) => reached.next == 0
  | _ => false

private def observeCreatedCell (key : Value) : State :=
  .running ⟨heap, frame⟩
    (.storeGlobal "marker" (.literal (.int 7))
      (.store output (.closure ref (fun _ => .owned 0))
        (.store output (.closureIndex (.readAttribute (.slot output) "__closure__") (.literal key))
          (.storeGlobal "class" (.readStockClass (.slot output)) (.ret (.read output)))))) []

#guard match runPrefix ∅ 12 (observeCreatedCell (.int (-1))) with
  | (_, .finished reached (.ok (.closureCell cell))) =>
    cell == ⟨0⟩ && reached.next == 2 &&
      (match reached.project.lookup cell with | some none => true | _ => false) &&
      match reached.project.lookupGlobal Closure.Executor.emptyGlobals "class" with
      | some (.stockBuiltin .cellType) => true
      | _ => false
  | _ => false

#guard match runPrefix ∅ 12 (observeCreatedCell (.bool true)) with
  | (_, .finished reached (.error (.raisedInstance (.message .indexError message)))) =>
    message == Core.Text.ofString "tuple index out of range" && reached.next == 2 &&
      let lookup := reached.project.lookupGlobal Closure.Executor.emptyGlobals
      (lookup "class").isNone && match lookup "marker" with | some (.int 7) => true | _ => false
  | _ => false

example (key : Value) := runPrefix_project ∅ 12 (observeCreatedCell key)

#guard match Closure.Executor.readClosureIndex withClosureTuple.project (.closureTuple ⟨0⟩) (.int 0) with
  | .error .invalidClosureTuple => true
  | _ => false

private def residual : HeapTable := heap.bind ⟨0⟩ (.int 7) (by decide)
private def result : Result := .error (.unboundLocal 1)
private def table : CodeRows := code (.read (.local 1))
private def deliver : State := .delivering residual [caller, older] result
private def receive : Closure.Executor.State := .receiving residual.project caller [older] result
private def propagate : Closure.Executor.State := .delivering residual.project [older] result

private theorem deliveryRun :
    (semantic table.project).Execution deliver.project [some (.resume result), none]
      propagate [deliver.project, receive, propagate] :=
  .stepL (Closure.Executor.StepWith.resume _ caller [older] result)
    (.stepL (Closure.Executor.StepWith.receiveError _ caller [older] (.unboundLocal 1)) (.refl _))

example : ∃ final states,
    (presented table).Execution deliver [some (.resume result), none] final states ∧
      states.map State.project = [deliver.project, receive, propagate] ∧ final.project = propagate :=
  execution_readback deliveryRun

private def globals : Closure.Executor.GlobalLookup := fun name =>
  if name = "argument" then some (.int 11) else none

private def startGlobal : State :=
  .running ⟨heap, frame⟩
    (.call output (.closure ref (fun _ => .owned 0)) [.readGlobal "argument"] rest) []

#guard
  match runPrefixIn (code (.read (.capture 0))) globals 12 startGlobal with
  | ([.enter _, .resume (.ok (.int 11)), .complete (.ok (.int 11))], .finished residual (.ok (.int 11))) =>
    match residual.rows.lookup 0 with
    | some (.int 11) => true
    | _ => false
  | _ => false

example : advanceIn table Closure.Executor.emptyGlobals startGlobal =
    some (none, .delivering withClosureTuple [] (.error (.nameError "argument"))) := rfl

example (value : Bool) : advanceIn table globals
    (.running ⟨heap, frame⟩ (.call output (.literal (.bool value)) [] rest) [older]) =
    some (none, .delivering heap [older] (.error .notCallable)) := rfl

private def returning (value : Value) : State :=
  .running (layout := calleeLayout)
    ⟨residual, ⟨fun _ => none, Fin.elim0, fun _ => ⟨0⟩⟩⟩ (.ret (.literal value)) [caller]

private def returned (value : Value) : Closure.Executor.State :=
  .delivering residual.project [caller] (.ok value)

private def resumed (value : Value) : Closure.Executor.State :=
  .receiving residual.project caller [] (.ok value)

private def stored (value : Value) : Closure.Executor.State :=
  let updated : Frame callerLayout := { frame with
    locals := fun slot => if slot = 0 then some value else frame.locals slot }
  .running residual.project updated rest []

private def delivered (value : Value) : Closure.Executor.State :=
  .delivering residual.project [] (.ok value)

private def completed (value : Value) : Closure.Executor.State :=
  .finished residual.project (.ok value)

private theorem returnedRun (value : Value) :
    (semanticIn table.project globals).Execution (returning value).project
      [none, some (.resume (.ok value)), none, none, some (.complete (.ok value))] (completed value)
      [(returning value).project, returned value, resumed value, stored value, delivered value, completed value] := by
  refine .stepL (.ret (.literal residual.project value)) (.stepL (.resume _ caller [] (.ok value)) ?_)
  refine .stepL (.receive rfl (.ok ?_)) (.stepL (.ret (.read residual.project output)) (.stepL (.complete _ _) (.refl _)))
  rfl

private theorem returnReadback (value : Value) :
    ∃ final states, (presentedIn table globals).Execution (returning value)
      [none, some (.resume (.ok value)), none, none, some (.complete (.ok value))] final states ∧
      states.map State.project =
        [(returning value).project, returned value, resumed value, stored value, delivered value, completed value] ∧
      final.project = completed value ∧ final.completion? = some (.ok value) := by
  obtain ⟨final, states, run, stateEq, finalEq⟩ := executionIn_readback (returnedRun value)
  have observed : Closure.Executor.observes final.project (.ok value) := by
    rw [finalEq]
    rfl
  exact ⟨final, states, run, stateEq, finalEq, (observes_iff final _).mp observed⟩

example :
    ∃ final states, (presentedIn table globals).Execution (returning Value.none)
      [none, some (.resume (.ok .none)), none, none, some (.complete (.ok .none))] final states ∧
      states.map State.project = [(returning Value.none).project, returned Value.none,
        resumed Value.none, stored Value.none, delivered Value.none, completed Value.none] ∧
      final.project = completed Value.none ∧ final.completion? = some (.ok .none) :=
  returnReadback Value.none

#guard
  match runPrefixIn table globals 5 (returning Value.none) with
  | ([.resume (.ok .none), .complete (.ok .none)], .finished finalHeap (.ok .none)) =>
    match finalHeap.rows.lookup 0 with
    | some (.int 7) => finalHeap.next == 1
    | _ => false
  | _ => false

private def ownedOutput : Slot callerLayout := .owned 0

private def assertionCaller : Call.Saved Closure.Executor.Continuation :=
  ⟨callerLayout, frame, some (.store ownedOutput, .ret (.read ownedOutput))⟩

private def assertionEnvironment : Snapshot calleeLayout :=
  ⟨residual, ⟨fun _ => none, Fin.elim0, fun _ => ⟨0⟩⟩⟩

private def assertionTail : Closure.Executor.Body calleeLayout :=
  .store (.capture 0) (.literal (.int 23)) (.ret (.literal (.int 5)))

-- The callee has already updated cell 0. Its tail and the caller's result
-- destination would both overwrite that cell if the assertion continued.
private def asserting (test : Closure.Executor.Operand calleeLayout) : State :=
  .running assertionEnvironment (.assert test assertionTail) [assertionCaller]

private def assertionFailure : Result := .error .assertionError

private theorem failingAssertionRun :
    (semanticIn table.project globals).Execution (asserting (.literal .none)).project
      [none, some (.resume assertionFailure), none, some (.complete assertionFailure)]
      (.finished residual.project assertionFailure)
      [(asserting (.literal .none)).project, .delivering residual.project [assertionCaller] assertionFailure,
        .receiving residual.project assertionCaller [] assertionFailure,
        .delivering residual.project [] assertionFailure, .finished residual.project assertionFailure] :=
  .stepL (.assertFalse (.literal residual.project .none) rfl)
    (.stepL (.resume _ _ _ _) (.stepL (.receiveError _ _ _ _) (.stepL (.complete _ _) (.refl _))))

example : ∃ final states, (presentedIn table globals).Execution (asserting (.literal .none))
      [none, some (.resume assertionFailure), none, some (.complete assertionFailure)] final states ∧
    states.map State.project = [(asserting (.literal .none)).project,
      .delivering residual.project [assertionCaller] assertionFailure,
      .receiving residual.project assertionCaller [] assertionFailure,
      .delivering residual.project [] assertionFailure, .finished residual.project assertionFailure] ∧
    final.project = .finished residual.project assertionFailure ∧ final.completion? = some assertionFailure := by
  obtain ⟨final, states, run, stateEq, finalEq⟩ := executionIn_readback failingAssertionRun
  have observed : Closure.Executor.observes final.project assertionFailure := by
    rw [finalEq]
    rfl
  exact ⟨final, states, run, stateEq, finalEq, (observes_iff final _).mp observed⟩

#guard
  match runPrefixIn table globals 4 (asserting (.literal .none)),
      runPrefixIn table globals 7 (asserting (.literal (.int (-1)))) with
  | ([.resume (.error .assertionError), .complete (.error .assertionError)],
      .finished failedHeap (.error .assertionError)),
    ([.resume (.ok (.int 5)), .complete (.ok (.int 5))], .finished passedHeap (.ok (.int 5))) =>
    match failedHeap.rows.lookup 0, passedHeap.rows.lookup 0 with
    | some (.int 7), some (.int 5) => failedHeap.next == 1 && passedHeap.next == 1
    | _, _ => false
  | _, _ => false

example : advanceIn table globals (asserting (.readGlobal "missing")) =
    some (none, .delivering residual [assertionCaller] (.error (.nameError "missing"))) := rfl

example : advanceIn table (fun _ => some (.bool false)) (asserting (.readGlobal "missing")) =
    some (none, .delivering residual [assertionCaller] assertionFailure) := rfl

private def assertionNext : Closure.Executor.State :=
  .running residual.project assertionEnvironment.frame assertionTail [assertionCaller]

private def acceptsEquality (test : Closure.Executor.Operand calleeLayout) : Prop :=
  ∃ next, advanceIn table globals (asserting test) = some (none, next) ∧ next.project = assertionNext

example : acceptsEquality (.eqInt (.slot (.capture 0)) 7) :=
  stepIn_iff.mp (Closure.Executor.stepIn_iff.mpr rfl)

example : acceptsEquality (.eqInt (.global "argument") 11) :=
  stepIn_iff.mp (Closure.Executor.stepIn_iff.mpr rfl)

example : ∃ next, advanceIn table globals (asserting (.eqInt (.slot (.capture 0)) 11)) = some (none, next) ∧
    next.project = .delivering residual.project [assertionCaller] assertionFailure :=
  stepIn_iff.mp (Closure.Executor.stepIn_iff.mpr rfl)

private def returningOperand (operand : Closure.Executor.Operand calleeLayout) : State :=
  .running assertionEnvironment (.ret operand) [assertionCaller]

example : ∃ next, advanceIn table globals
    (returningOperand (.addInt (.read (.capture 0)) (.addInt (.literal (.bool true)) (.readGlobal "argument")))) =
      some (none, next) ∧ next.project = .delivering residual.project [assertionCaller] (.ok (.int 19)) :=
  stepIn_iff.mp (Closure.Executor.stepIn_iff.mpr rfl)

example : ∃ next, advanceIn table globals
    (returningOperand (.addInt (.read (.local 0)) (.readGlobal "missing"))) = some (none, next) ∧
    next.project = .delivering residual.project [assertionCaller] (.error (.unboundLocal 0)) :=
  stepIn_iff.mp (Closure.Executor.stepIn_iff.mpr rfl)

example : ∃ next, advanceIn table globals
    (returningOperand (.addInt (.literal .none) (.readGlobal "missing"))) = some (none, next) ∧
    next.project = .delivering residual.project [assertionCaller] (.error (.nameError "missing")) :=
  stepIn_iff.mp (Closure.Executor.stepIn_iff.mpr rfl)

example : ∃ next, advanceIn table globals
    (returningOperand (.addInt (.literal .none) (.readGlobal "argument"))) = some (none, next) ∧
    next.project = .delivering residual.project [assertionCaller] (.error .additionTypeError) :=
  stepIn_iff.mp (Closure.Executor.stepIn_iff.mpr rfl)

private def returnGlobal : State :=
  .running assertionEnvironment
    (.returnCall (.readGlobal "target")
      [.binaryInt .mul (.read (.capture 0)) (.literal (.int 3))])
    [assertionCaller]

private def returnGlobalLookup : Closure.Executor.GlobalLookup := fun name =>
  if name == "target" then some (.function (Function.ofCaptureList ref [⟨0⟩] rfl)) else none

#guard
  match runPrefixIn (code (.read (.capture 0))) returnGlobalLookup 16 returnGlobal with
  | ([.enter _, .resume (.ok (.int 21)), .resume (.ok (.int 21)), .complete (.ok (.int 21))],
      .finished finalHeap (.ok (.int 21))) =>
    match finalHeap.rows.lookup 0 with
    | some (.int 21) => finalHeap.next == 1
    | _ => false
  | _ => false

example : advanceIn table globals returnGlobal =
    some (none, .delivering residual [assertionCaller] (.error (.nameError "target"))) := rfl

private def missingEquality : State := asserting (.eqInt (.global "missing") 0)
private def missingResult : Result := .error (.nameError "missing")

private theorem missingEqualityRun :
    (semanticIn table.project globals).Execution missingEquality.project
      [none, some (.resume missingResult), none, some (.complete missingResult)]
      (.finished residual.project missingResult)
      [missingEquality.project, .delivering residual.project [assertionCaller] missingResult,
        .receiving residual.project assertionCaller [] missingResult,
        .delivering residual.project [] missingResult, .finished residual.project missingResult] :=
  .stepL (Closure.Executor.stepIn_iff.mpr rfl)
    (.stepL (.resume _ _ _ _) (.stepL (.receiveError _ _ _ _) (.stepL (.complete _ _) (.refl _))))

example : ∃ final states, (presentedIn table globals).Execution missingEquality
      [none, some (.resume missingResult), none, some (.complete missingResult)] final states ∧
    states.map State.project = [missingEquality.project, .delivering residual.project [assertionCaller] missingResult,
      .receiving residual.project assertionCaller [] missingResult,
      .delivering residual.project [] missingResult, .finished residual.project missingResult] ∧
    final.project = .finished residual.project missingResult :=
  executionIn_readback missingEqualityRun

private def unboundEquality : State :=
  .running { assertionEnvironment with heap } (.assert (.eqInt (.slot (.capture 0)) 0) assertionTail)
    [assertionCaller]

example : ∃ next, advanceIn table globals unboundEquality = some (none, next) ∧
    next.project = .delivering heap.project [assertionCaller] (.error (.unboundCapture 0)) :=
  stepIn_iff.mp (Closure.Executor.stepIn_iff.mpr rfl)

private def danglingEquality : State :=
  .running { assertionEnvironment with heap := HeapTable.empty }
    (.assert (.eqInt (.slot (.capture 0)) 0) assertionTail) [assertionCaller]

example : ∃ next, advanceIn table globals danglingEquality = some (some (.fault (.danglingCell ⟨0⟩)), next) ∧
    next.project = .faulted HeapTable.empty.project [assertionCaller] (.danglingCell ⟨0⟩) :=
  stepIn_iff.mp (Closure.Executor.stepIn_iff.mpr rfl)

private def compares (value : Value) (right : Int) : Except Failure Value :=
  let test : Closure.Executor.Operand calleeLayout := .eqInt (.global "value") right
  test.evalIn (fun _ => some value) residual.project assertionEnvironment.frame

example : compares (.int 7) 7 = .ok (.bool true) := rfl
example : compares (.int 7) 0 = .ok (.bool false) := rfl
example : compares (.bool false) 0 = .ok (.bool true) := rfl
example : compares (.bool true) 1 = .ok (.bool true) := rfl
example : compares (.bool true) 2 = .ok (.bool false) := rfl
example : compares .none 0 = .ok (.bool false) := rfl
example : compares (.function (frame.closure ref (fun _ => .owned 0))) 0 = .ok (.bool false) := rfl

private def execInput : HeapTable :=
  let heap := HeapTable.empty.reserve 3
  let marker := Core.Text.ofString "marker"
  let heap := heap.bind ⟨0⟩ (.dictionaryData [(.text marker, .int 17)]) (by decide)
  let heap := heap.bind ⟨1⟩ (.dictionaryData [(.text marker, .int 17)]) (by decide)
  heap.bind ⟨2⟩ (.dictionaryData []) (by decide)

private def execResult (source : Core.Text) :=
  Closure.Executor.invokeStockExecWith preparation execInput (some ⟨0⟩) some
    [.text source, .dictionary ⟨2⟩]

private def readExecTarget (heap : HeapTable) (key : String) : Except Failure Value :=
  Closure.Executor.readItemIndex heap.project (.dictionary ⟨2⟩) (.text (Core.Text.ofString key))

#guard match execResult (Core.Text.ofString "x = marker
saved = __builtins__") with
  | .ok .none reached =>
    reached.next == execInput.next &&
    (match readExecTarget reached "__builtins__", readExecTarget reached "saved", readExecTarget reached "x" with
      | .ok (.dictionary first), .ok (.dictionary saved), .ok (.int 17) => first == ⟨0⟩ && saved == first
      | _, _, _ => false)
  | _ => false

#guard match Core.Text.ofPoints? [120, 61, 49, 10, 0] with
  | some source =>
    match execResult source with
    | .error (.defined (.raisedInstance (.message .syntaxError message))) reached =>
      reached.next == execInput.next &&
      message == Core.Text.ofString "source code string cannot contain null bytes" &&
      (match readExecTarget reached "__builtins__", readExecTarget reached "x" with
       | .ok (.dictionary object), .error (.defined (.missingDictionaryKey _)) => object == ⟨0⟩
       | _, _ => false)
    | _ => false
  | none => false

#guard match execResult (Core.Text.ofString "x = marker
y = unknown") with
  | .error (.defined (.nameError "unknown")) reached =>
      match readExecTarget reached "__builtins__", readExecTarget reached "x" with
      | .ok (.dictionary object), .ok (.int 17) => object == ⟨0⟩
      | _, _ => false
  | _ => false

#guard match Closure.Executor.invokeStockExecWith preparation execInput (some ⟨3⟩) some
    [.text (Core.Text.ofString "pass"), .dictionary ⟨2⟩] with
  | .error .unsupportedPreparedCall reached =>
    reached.project.dictionaryEntries? ⟨2⟩ == some [] && reached.next == execInput.next
  | _ => false

private def printLookup : Closure.Executor.GlobalLookup :=
  fun name => if name == "print" then some (.stockBuiltin .print) else none

private def printArguments (arguments : List (Closure.Executor.Operand callerLayout)) : State :=
  .running ⟨heap, frame⟩ (.invoke (.readGlobal "print") arguments none) []

private def earlierDictionary : Closure.Executor.Operand callerLayout :=
  .dictionaryDisplay [(.int 1, .int 2)]

#guard match advanceIn ∅ printLookup
    (printArguments [earlierDictionary, .read (.owned 0), .dictionaryDisplay []]) with
  | some (none, .delivering reached [] (.error (.unboundOwned 0))) =>
    reached.next == 2 && reached.project.dictionaryEntries? ⟨1⟩ == some [(.int 1, .int 2)]
  | _ => false

#guard match advanceIn ∅ Closure.Executor.emptyGlobals
    (printArguments [earlierDictionary, .read (.owned 0)]) with
  | some (none, .delivering reached [] (.error (.nameError "print"))) =>
    reached.next == 1
  | _ => false

#guard match advanceIn ∅ printLookup (printArguments [earlierDictionary]) with
  | some (some (.fault .unsupportedPreparedCall), .faulted reached [] .unsupportedPreparedCall) =>
    reached.next == 2 && reached.project.dictionaryEntries? ⟨1⟩ == some [(.int 1, .int 2)]
  | _ => false

private def partialImport : State :=
  let moduleValue : LocalModule := ⟨"sample", "/manifest/sample.py", [("x", .int 5)], .local⟩
  let saved : Slot callerLayout := .local 0
  let read field := Closure.Executor.Operand.localModuleRead (.member (.slot saved) field true)
  .running ⟨heap, frame⟩
    (.store saved (.localModuleRead (.resolve "sample" (some moduleValue)))
      (.storeGlobal "early" (read "x")
        (.storeGlobal "missing" (read "absent")
          (.storeGlobal "late" (read "x") (.ret (.literal .none)))))) []

#guard match runPrefix (∅ : CodeRows) 8 partialImport with
  | (_, .finished reached (.error (.raisedInstance (.message .importError message)))) =>
    let lookup := reached.project.lookupGlobal Closure.Executor.emptyGlobals
    message == Core.Text.ofString "cannot import name 'absent' from 'sample' (/manifest/sample.py)" &&
      (match lookup "early" with | some (.int 5) => true | _ => false) &&
      (lookup "missing").isNone && (lookup "late").isNone && reached.next == heap.next
  | _ => false

private def childImport : State :=
  let parent : LocalModule := ⟨"package", "/manifest/package/__init__.py", [], .local⟩
  let child : LocalModule := ⟨"package.leaf", "/manifest/package/leaf.py", [("x", .int 5)], .local⟩
  let link : Closure.Executor.LocalModuleChild :=
    ⟨"package", "package.leaf", some (parent, true), some child⟩
  let missing : Closure.Executor.LocalModuleChild :=
    ⟨"package", "package.missing", link.parent, none⟩
  .running ⟨heap, frame⟩
    (.storeGlobal "package" (.localModuleRead (.resolveChild link false))
      (.storeGlobal "leaf" (.localModuleRead (.resolveChild link true))
        (.storeGlobal "unreached" (.localModuleRead (.resolveChild missing true))
          (.ret (.literal .none))))) []

#guard match runPrefix (∅ : CodeRows) 8 childImport with
  | (_, .finished reached (.error (.raisedInstance (.message .moduleNotFoundError message)))) =>
    let lookup := reached.project.lookupGlobal Closure.Executor.emptyGlobals
    let read := (lookup "package").elim (.error .unsupportedPreparedCall) fun value =>
      Closure.Executor.readLocalModuleMember reached.project value "leaf" false
    message == Core.Text.ofString "No module named 'package.missing'" &&
      (match read, lookup "leaf" with
        | .ok (.localModule left), some (.localModule right) => left == right
        | _, _ => false) &&
      (lookup "unreached").isNone && reached.next == heap.next + 1
  | _ => false

private def stockImport (field : String) : State :=
  let resolve := Closure.Executor.Operand.localModuleRead (.resolve "types" (some LocalModule.stockTypes3135))
  let read name member := Closure.Executor.Operand.readAttribute (.global name) member
  .running ⟨heap, frame⟩ (.storeGlobal "held" resolve (.storeGlobal "again" resolve
    (.storeGlobal "selected" (read "held" "GeneratorType")
      (.storeGlobal "selected" (read "again" field) (.ret (.readGlobal "selected")))))) []

example (field : String) :
    (advance ∅ (stockImport field)).map Transition.project =
      Closure.Executor.advance ((∅ : CodeRows).project) (stockImport field).project :=
  advance_project ∅ (stockImport field)

example (field : String) (fuel : Nat) :
    let reached := runPrefix ∅ fuel (stockImport field)
    (reached.1, reached.2.project) =
      Closure.Executor.runPrefix ((∅ : CodeRows).project) fuel (stockImport field).project :=
  runPrefix_project ∅ fuel (stockImport field)

#guard match runPrefix ∅ 12 (stockImport "GeneratorType") with
  | (_, .finished reached (.ok (.stockBuiltin .generatorType))) =>
    let lookup := reached.project.lookupGlobal Closure.Executor.emptyGlobals
    reached.next == heap.next && match lookup "held", lookup "again" with
    | some (.localModule lhs), some (.localModule rhs) => lhs == rhs && lhs == LocalModule.stockTypes3135
    | _, _ => false
  | _ => false

#guard match runPrefix ∅ 12 (stockImport "_g") with
  | (_, .finished reached (.error (.raisedInstance (.message .attributeError message)))) =>
    message == Core.Text.ofString "module 'types' has no attribute '_g'" && reached.next == heap.next &&
      match reached.project.lookupGlobal Closure.Executor.emptyGlobals "selected" with
      | some (.stockBuiltin .generatorType) => true
      | _ => false
  | _ => false

#guard ([("BuiltinFunctionType", .builtinFunctionType), ("BuiltinMethodType", .builtinFunctionType),
    ("TracebackType", .tracebackType), ("CodeType", .codeType), ("FrameType", .frameType),
    ("FunctionType", .functionType), ("MethodType", .methodType),
    ("CellType", .cellType)] : List (String × StockBuiltin)).all fun (field, expected) =>
  match runPrefix ∅ 12 (stockImport field) with
  | (_, .finished reached (.ok (.stockBuiltin actual))) => actual == expected && reached.next == heap.next
  | _ => false

#guard match runPrefix ∅ 12 (stockImport "LambdaType") with
  | (_, .faulted reached [] .unsupportedPreparedCall) => reached.next == heap.next
  | _ => false

private def coldPlan (writes : ColdPackage.Bindings) : ColdPackage.Plan :=
  ⟨"package", "/manifest/package/__init__.py", "leaf", "/manifest/package/leaf.py",
    writes, [.assign "earlier" 9, .readParent "x" "seen", .assertInteger "seen" 5],
    "y", 5, "y", true⟩

private def coldImport (writes : ColdPackage.Bindings) : State :=
  let operand := Closure.Executor.Operand.localModuleRead (.resolveCold (coldPlan writes))
  .running ⟨heap, frame⟩ (.storeGlobal "parent" operand
    (.storeGlobal "again" operand (.ret (.literal .none)))) []

#guard match runPrefix (∅ : CodeRows) 8 (coldImport [("x", 1), ("x", 5)]) with
  | (_, .finished reached (.ok .none)) =>
    let lookup := reached.project.lookupGlobal Closure.Executor.emptyGlobals
    match lookup "parent", lookup "again" with
    | some (.localModule first), some (.localModule second) =>
      first == second && first.exports.lookup "y" == some (.int 5) && reached.next == heap.next + 2 &&
        (match Closure.Executor.readLocalModuleMember reached.project (.localModule first) "leaf" false with
        | .ok (.localModule child) => child.exports.lookup "seen" == some (.int 5)
        | _ => false)
    | _, _ => false
  | _ => false

#guard match runPrefix (∅ : CodeRows) 8 (coldImport []) with
  | (_, .finished reached (.error (.raisedInstance (.message .importError _)))) =>
    reached.next == heap.next &&
      ((reached.project.lookupGlobal Closure.Executor.emptyGlobals) "parent").isNone
  | _ => false

#guard match (coldPlan []).initialize with
  | .error (.missingParentMember "x") reached =>
    reached.parent.isNone && reached.child.isNone && !reached.published &&
      reached.trace.reverse == [.register .parent, .register .child, .write .child "earlier" 9,
        .readParent "x" none, .remove .child, .remove .parent]
  | _ => false

#guard match (coldPlan [("x", 5)]).initialize with
  | .ok () reached => reached.published && reached.trace.reverse == [
      .register .parent, .write .parent "x" 5, .register .child, .write .child "earlier" 9,
      .readParent "x" (some 5), .write .child "seen" 5, .check .child "seen" 5,
      .write .child "y" 5, .publishChild, .readChild "y" 5, .write .parent "y" 5, .check .parent "y" 5]
  | _ => false

private def moduleClass (bases : List (Class.BasePart (Closure.Executor.Operand callerLayout)))
    (read : Class.Read callerLayout) : State :=
  let plan : Class.Plan callerLayout (Closure.Executor.Operand callerLayout) :=
    ⟨"C", bases, [("x", read), ("y", .namespaceName "x")], none, none, none, []⟩
  .running ⟨heap, frame⟩ (.defineClass (.local 0) plan
    (.storeGlobal "C" (.read (.local 0))
      (.storeGlobal "Alias" (.readGlobal "C")
        (.assert (.classObservation (.same "Alias" "C")) (.ret (.readGlobal "C")))))) []

private def moduleClassGlobals : Closure.Executor.GlobalLookup
  | "__name__" => some (.text (Core.Text.ofString "example"))
  | "C" => some (.int 13)
  | "seed" => some (.int 7)
  | "int" => some (.stockBuiltin .int)
  | "object" => some .stockObjectClass
  | "list" => some .stockListClass
  | _ => none

#guard match runPrefixWith (∅ : CodeRows) moduleClassGlobals .stock 12
    (moduleClass [] (.namespaceName "seed")) with
  | (_, .finished reached (.ok (.linkedClass cls))) =>
    cls.identity.address == heap.next && reached.next == heap.next + 1 &&
      cls.attributes.lookup "y" == some (.int 7)
  | _ => false

#guard match runPrefixWith (∅ : CodeRows) moduleClassGlobals .stock 12
    (moduleClass [.single (.literal (.int 1))] (.namespaceName "missing")) with
  | (_, .finished reached (.error (.nameError "missing"))) =>
    reached.next == heap.next &&
      (match reached.project.lookupGlobal moduleClassGlobals "C" with | some (.int 13) => true | _ => false)
  | _ => false

#guard match runPrefixWith (∅ : CodeRows) moduleClassGlobals .stock 12
    (moduleClass [.tupleDisplay [.readGlobal "int", .readGlobal "object"]] (.namespaceName "seed")) with
  | (_, .finished reached (.ok (.linkedClass cls))) =>
    reached.next == heap.next + 1 &&
      cls.hierarchy == some ⟨[.int, .object], .int, [.int, .object]⟩ && cls.attributes.lookup "y" == some (.int 7)
  | _ => false

#guard match runPrefixWith (∅ : CodeRows) moduleClassGlobals .stock 12
    (moduleClass [.single (.readGlobal "int"), .tupleDisplay [.readGlobal "list"]] (.namespaceName "seed")) with
  | (_, .finished reached (.error (.raisedInstance (.message .typeError message)))) =>
    message == Core.Text.ofString "multiple bases have instance lay-out conflict" && reached.next == heap.next &&
      (match reached.project.lookupGlobal moduleClassGlobals "C" with | some (.int 13) => true | _ => false)
  | _ => false

-- An allocation in a reached tuple item survives; the later missing read
-- prevents expansion of the tail and prevents the destination store.
#guard match runPrefixWith (∅ : CodeRows) moduleClassGlobals .stock 12
    (moduleClass [.tupleDisplay [.preparedCall (.global "object") [], .readGlobal "missing"],
      .single (.preparedCall (.global "object") [])] (.namespaceName "seed")) with
  | (_, .finished reached (.error (.nameError "missing"))) =>
    reached.next == heap.next + 1 &&
      (match reached.project.lookupGlobal moduleClassGlobals "C" with | some (.int 13) => true | _ => false)
  | _ => false

-- A matching live heap token alone is insufficient: inconsistent stored
-- MRO metadata cannot be reused as the ancestry of a new class.
#guard
  let definition : LinkedClass := ⟨⟨0⟩, "Bad", Core.Text.ofString "example", none, [], none,
    some ⟨[.int, .object], .int, [.object, .int]⟩, none, none, [], none, none⟩
  let (_, reached) := Closure.Heap.empty.allocate (.linkedClass definition)
  match Class.vectorBase reached (.linkedClass definition) with
  | .error .unsupportedClass => true
  | _ => false

private def typeGlobals : Closure.Executor.GlobalLookup
  | "type" => some .stockTypeClass
  | "TypeError" => some (.exceptionClass .typeError)
  | "___assertRaises" => some (.assertRaisesHelper none)
  | name => moduleClassGlobals name

private def metaclassPlan (name : String) (base explicit : Option String) :
    Class.Plan callerLayout (Closure.Executor.Operand callerLayout) :=
  ⟨name, base.toList.map (fun key => .single (.readGlobal key)), [], none, explicit.map (.readGlobal ·), none, []⟩

#guard
  let start : State := .running ⟨heap, frame⟩ (.defineClass (.local 0) (metaclassPlan "M" (some "type") none)
    (.storeGlobal "M" (.read (.local 0)) (.defineClass (.local 0) (metaclassPlan "C" none (some "M"))
      (.ret (.read (.local 0)))))) []
  match runPrefixWith (∅ : CodeRows) typeGlobals .stock 12 start with
  | (_, .finished reached (.ok (.linkedClass cls))) =>
    reached.next == heap.next + 2 && cls.identity.address == heap.next + 1 &&
      cls.metaclass == some ⟨heap.next⟩ && cls.hierarchy == some ⟨[.object], .object, [.object]⟩ &&
      (match reached.project.lookupGlobal typeGlobals "M" with
       | some (.linkedClass m) => Class.passiveMetaclass reached.project m && m.hierarchy == some Class.typeHierarchy
       | _ => false)
  | _ => false

-- A forged namespace entry cannot be skipped, even at a matching live identity.
#guard
  let cls : LinkedClass := ⟨⟨0⟩, "M", Core.Text.ofString "example", none,
    [("__prepare__", .int 1)], none, some Class.typeHierarchy, none, none, [], none, none⟩
  let (_, reached) := Closure.Heap.empty.allocate (.linkedClass cls)
  match Class.requestedMetaclass reached (some (.linkedClass cls)) with
  | .error .unsupportedClass => true
  | _ => false

private def typeCall (bases : List (TupleItem callerLayout))
    (entries : List Core.Module.Dictionary.Entry := []) (caught := false) : State :=
  let assertion := if caught then some (.global "TypeError", .global "type") else none
  let callee := if caught then "___assertRaises" else "type"
  let plan : Closure.Executor.StockTypeCall callerLayout :=
    ⟨.global callee, assertion, .literal (.text (Core.Text.ofString "Made")), .inl bases, .inl entries⟩
  .running ⟨heap, frame⟩ (.storeGlobal "C" (.stockTypeCall plan) (.ret (.readGlobal "C"))) []

private def moduleEntry : Core.Module.Dictionary.Entry :=
  (.text (Core.Text.ofString "__module__"), .text (Core.Text.ofString "explicit"))

#guard match runPrefixWith (∅ : CodeRows) typeGlobals .missing 8 (typeCall [.global "missing"]) with
  | (_, .finished reached (.error (.nameError "missing"))) => reached.next == heap.next
  | _ => false

#guard match runPrefixWith (∅ : CodeRows) typeGlobals .missing 8
    (typeCall [.global "object", .global "object"]) with
  | (_, .finished reached (.error (.raisedInstance (.message .typeError message)))) =>
    message == Core.Text.ofString "duplicate base class object" && reached.next == heap.next + 1 &&
      reached.project.dictionaryEntries? ⟨heap.next⟩ == some [] &&
      (match reached.project.lookupGlobal typeGlobals "C" with | some (.int 13) => true | _ => false)
  | _ => false

#guard match runPrefixWith (∅ : CodeRows) typeGlobals .missing 8 (typeCall [] [moduleEntry]) with
  | (_, .finished reached (.ok (.linkedClass cls))) =>
    reached.next == heap.next + 2 && reached.project.dictionaryEntries? ⟨heap.next⟩ == some [moduleEntry] &&
      cls.identity.address == heap.next + 1 && cls.hierarchy == some ⟨[.object], .object, [.object]⟩
  | _ => false

-- The class itself was constructed before the helper raised AssertionError.
#guard match runPrefixWith (∅ : CodeRows) typeGlobals .missing 8 (typeCall [] [moduleEntry] true) with
  | (_, .finished reached (.error .assertionError)) =>
    reached.next == heap.next + 2 &&
      (match reached.project.lookupGlobal typeGlobals "C" with | some (.int 13) => true | _ => false)
  | _ => false

private def initRef : CodeRef := ⟨0, olderLayout⟩

private def initRows : CodeRows := (∅ : CodeRows).insert initRef.key
  ⟨olderLayout, { parameters := ⟨[.local 0], by decide⟩, body := .ret (.readGlobal "seed") }⟩

private def moduleInitializer : State :=
  let method : Class.Method callerLayout := ⟨"__init__", initRef, Fin.elim0⟩
  let plan : Class.Plan callerLayout (Closure.Executor.Operand callerLayout) :=
    ⟨"A", [], [("seed", .literal .none)], some (method, []), none, none, []⟩
  .running ⟨heap, frame⟩ (.defineClass output plan
    (.storeGlobal "A" (.read output)
      (.call output (.readGlobal "A") [] (.storeGlobal "C" (.read output) rest)))) []

example (fuel : Nat) :
    let reached := runPrefixWith initRows moduleClassGlobals .stock fuel moduleInitializer
    (reached.1, reached.2.project) = Closure.Executor.runPrefixWith initRows.project
      moduleClassGlobals .stock fuel moduleInitializer.project :=
  runPrefixWith_project initRows moduleClassGlobals .stock fuel moduleInitializer

#guard match runPrefixWith initRows moduleClassGlobals .stock 20 moduleInitializer with
  | (_, .finished reached (.error (.raisedInstance (.message .typeError message)))) =>
    let read := reached.project.lookupGlobal moduleClassGlobals
    message == Core.Text.ofString "__init__() should return None, not 'int'" &&
      reached.next == heap.next + 3 &&
      (match read "A", read "C", reached.project.lookup ⟨heap.next + 1⟩ with
        | some (.linkedClass cls), some (.int 13),
            some (some (.linkedInstanceData instanceValue (some dictionary))) =>
          cls.identity == instanceValue.classId && cls.attributes.lookup "seed" == some .none &&
            reached.project.dictionaryEntries? dictionary == some []
        | _, _, _ => false)
  | _ => false

private def prepareLayout : Layout := ⟨3, 0, 0⟩
private def prepareRef : CodeRef := ⟨0, prepareLayout⟩
private def prepareRows : CodeRows := (∅ : CodeRows).insert prepareRef.key
  ⟨prepareLayout, {
    parameters := ⟨[.local ⟨0, by decide⟩, .local ⟨1, by decide⟩, .local ⟨2, by decide⟩], by decide⟩
    body := .ret (.readGlobal "seed") }⟩

private def retainPrepare : State :=
  let method : Class.Method callerLayout := ⟨"__prepare__", prepareRef, Fin.elim0⟩
  let plan := { metaclassPlan "M" (some "type") none with
    method := some (method, [])
    prepareKeywords := some "kwargs" }
  .running ⟨heap, frame⟩ (.defineClass output plan (.ret (.read output))) []

example (fuel : Nat) :
    let reached := runPrefixWith prepareRows typeGlobals .stock fuel retainPrepare
    (reached.1, reached.2.project) = Closure.Executor.runPrefixWith prepareRows.project
      typeGlobals .stock fuel retainPrepare.project :=
  runPrefixWith_project prepareRows typeGlobals .stock fuel retainPrepare

#guard match runPrefixWith prepareRows typeGlobals .stock 12 retainPrepare with
  | (_, .finished reached (.ok (.linkedClass cls))) =>
    reached.next == heap.next + 1 && cls.hierarchy == some Class.typeHierarchy &&
      cls.prepareKeywords == some "kwargs" &&
      cls.method.any (fun (name, fn) => name == "__prepare__" && fn.code == prepareRef) &&
      !Class.passiveMetaclass reached.project cls &&
      (match Class.requestedMetaclass reached.project (some (.linkedClass cls)),
          Class.initializer reached.project cls with
       | .error .unsupportedClass, .error .unsupportedClass => true
       | _, _ => false)
  | _ => false

private def prepareBody : Closure.Executor.Body prepareLayout :=
  let bases := Closure.Executor.Operand.read (.local ⟨1, by decide⟩)
  let kwargs := Closure.Executor.Operand.read (.local ⟨2, by decide⟩)
  let text name := Closure.Executor.Operand.literal (.text (Core.Text.ofString name))
  .assert (.stockEquality false bases (.tuple []))
    (.assert (.stockEquality false (.sequenceIndex kwargs (text "x")) (.literal (.int 5)))
      (.assert (.dictionaryMembership true (text "metaclass") kwargs)
        (.ret (.dictionaryDisplay [(.text (Core.Text.ofString "a"), .int 1)]))))

private def boundPrepare (bases kwargs : Value) : State :=
  let input := (HeapTable.empty.reserve 1).bind ⟨0⟩
    (.dictionaryData [(.text (Core.Text.ofString "x"), .int 5)]) (by decide)
  let frame : Frame prepareLayout := ⟨fun index => some (if index.val == 1 then bases else kwargs),
    Fin.elim0, Fin.elim0⟩
  .running ⟨input, frame⟩ prepareBody []

example (fuel : Nat) (bases kwargs : Value) :
    let reached := runPrefixWith (∅ : CodeRows) typeGlobals .stock fuel (boundPrepare bases kwargs)
    (reached.1, reached.2.project) = Closure.Executor.runPrefixWith (∅ : CodeRows).project
      typeGlobals .stock fuel (boundPrepare bases kwargs).project :=
  runPrefixWith_project (∅ : CodeRows) typeGlobals .stock fuel (boundPrepare bases kwargs)

#guard match runPrefixWith (∅ : CodeRows) typeGlobals .stock 12 (boundPrepare (.tuple []) (.dictionary ⟨0⟩)) with
  | (_, .finished reached (.ok (.dictionary object))) =>
    reached.next == 2 && object.address == 1 &&
      reached.project.dictionaryEntries? object == some [(.text (Core.Text.ofString "a"), .int 1)]
  | _ => false

-- A false tuple test precedes all dictionary checks, even on a stale handle.
#guard match runPrefixWith (∅ : CodeRows) typeGlobals .stock 12 (boundPrepare (.tuple [.int 1]) (.dictionary ⟨42⟩)) with
  | (_, .finished reached (.error .assertionError)) => reached.next == 1
  | _ => false

#guard match runPrefixWith (∅ : CodeRows) typeGlobals .stock 12 (boundPrepare (.tuple []) (.dictionary ⟨42⟩)) with
  | (_, .faulted reached _ .unsupportedDictionaryOperand) => reached.next == 1
  | _ => false

private def retainedHooks (late : Class.Assignments callerLayout) : State :=
  let plan := { metaclassPlan "C" (some "type") none with
    assignments := [("x", .literal (.int 4))]
    hooks := [⟨.prepare, prepareRef, some "kwargs", [("y", .namespaceName "x")], ["name", "bases"], false, true⟩,
      ⟨.allocate, ⟨1, ⟨5, 0, 0⟩⟩, some "kwargs", late, [], false, true⟩] }
  .running ⟨heap, frame⟩ (.defineClass output plan (.storeGlobal "C" (.read output) (.ret (.read output)))) []

example (fuel : Nat) (late : Class.Assignments callerLayout) :
    let reached := runPrefixWith (∅ : CodeRows) typeGlobals .stock fuel (retainedHooks late)
    (reached.1, reached.2.project) = Closure.Executor.runPrefixWith (∅ : CodeRows).project
      typeGlobals .stock fuel (retainedHooks late).project :=
  runPrefixWith_project (∅ : CodeRows) typeGlobals .stock fuel (retainedHooks late)

#guard match runPrefixWith (∅ : CodeRows) typeGlobals .stock 12 (retainedHooks []) with
  | (_, .finished reached (.ok (.linkedClass cls))) =>
    match cls.hooks with
    | [.prepare fn, .staticNew wrapper] =>
      fn.function.code == prepareRef && wrapper.wrapped.function.code.key == 1 &&
        wrapper.owner == cls.identity && cls.attributes.lookup "y" == some (.int 4) &&
        reached.next == heap.next + 1 && !Class.passiveMetaclass reached.project cls &&
        (match Class.initializer reached.project cls with | .error .unsupportedClass => true | _ => false)
    | _ => false
  | _ => false

#guard match runPrefixWith (∅ : CodeRows) typeGlobals .stock 12
    (retainedHooks [("z", .namespaceName "missing")]) with
  | (_, .finished reached (.error (.nameError "missing"))) =>
    reached.next == heap.next && (match reached.project.lookupGlobal typeGlobals "C" with | some (.int 13) => true | _ => false)
  | _ => false

private def directNewGlobals : Closure.Executor.GlobalLookup
  | "name" => some (.text (Core.Text.ofString "K"))
  | "bases" => some (.tuple [])
  | "namespace" => some (.dictionary ⟨heap.next⟩)
  | other => typeGlobals other

private def directNewStart (receiver : String) : State :=
  let plan := { metaclassPlan "M" (some "type") none with
    hooks := [⟨.allocate, prepareRef, none, [], [], false, true⟩, ⟨.initialize, prepareRef, none, [], [], false, true⟩] }
  let key (s : String) : Core.Module.Dictionary.Atom := .text (Core.Text.ofString s)
  let input := preparation.allocate heap (.dictionaryData
    [(key "__module__", key "from_input"), (key "a", .int 7)])
  let call : Closure.Executor.ExplicitTypeNew callerLayout :=
    ⟨.global receiver, .global "M", .global "name", .global "bases", .global "namespace"⟩
  .running ⟨input, frame⟩ (.defineClass output plan
    (.storeGlobal "M" (.read output) (.ret (.explicitTypeNew call)))) []

example (fuel : Nat) (receiver : String) :
    let reached := runPrefixWith (∅ : CodeRows) directNewGlobals .stock fuel (directNewStart receiver)
    (reached.1, reached.2.project) = Closure.Executor.runPrefixWith (∅ : CodeRows).project
      directNewGlobals .stock fuel (directNewStart receiver).project :=
  runPrefixWith_project (∅ : CodeRows) directNewGlobals .stock fuel (directNewStart receiver)

#guard match runPrefixWith (∅ : CodeRows) directNewGlobals .stock 12 (directNewStart "type") with
  | (_, .finished reached (.ok (.linkedClass cls))) =>
    cls.identity.address == heap.next + 2 && reached.next == heap.next + 3 &&
      cls.metaclass == some ⟨heap.next + 1⟩ && cls.attributes.lookup "a" == some (.int 7) &&
      cls.moduleName == Core.Text.ofString "from_input" &&
      (match Class.actualMetaclassAt reached.project cls ⟨heap.next + 1⟩ with
       | .ok metaClass => !Class.passiveMetaclass reached.project metaClass
       | _ => false)
  | _ => false

#guard match runPrefixWith (∅ : CodeRows) directNewGlobals .stock 12 (directNewStart "absent") with
  | (_, .finished reached (.error (.nameError "absent"))) => reached.next == heap.next + 2
  | _ => false

private def preparedBridgeStart (assignments : List (String × Class.Prepared.Read)) : State :=
  let plan := metaclassPlan "M" (some "type") none
  let key := Class.Prepared.key
  let input := preparation.allocate heap (.dictionaryData [(key "a", .int 7)])
  let body : Class.Prepared.Plan := ⟨"K", 17, assignments⟩
  let call : Closure.Executor.ExplicitTypeNew callerLayout :=
    ⟨.global "type", .global "M", .global "name", .global "bases", .global "namespace"⟩
  .running ⟨input, frame⟩ (.defineClass output plan (.storeGlobal "M" (.read output)
    (.store output (.preparedClassBody (.global "namespace") body) (.ret (.explicitTypeNew call))))) []

example (fuel : Nat) (assignments : List (String × Class.Prepared.Read)) :
    let reached := runPrefixWith (∅ : CodeRows) directNewGlobals .stock fuel (preparedBridgeStart assignments)
    (reached.1, reached.2.project) = Closure.Executor.runPrefixWith (∅ : CodeRows).project
      directNewGlobals .stock fuel (preparedBridgeStart assignments).project :=
  runPrefixWith_project (∅ : CodeRows) directNewGlobals .stock fuel (preparedBridgeStart assignments)

#guard match runPrefixWith (∅ : CodeRows) directNewGlobals .stock 16
    (preparedBridgeStart [("b", .name "a")]) with
  | (_, .finished reached (.ok (.linkedClass cls))) =>
    let lookup := Core.Module.Dictionary.namespaceLookup
    let key := Class.Prepared.key
    match reached.project.namespaceDictionaryEntries? ⟨heap.next⟩, cls.copiedNamespace with
    | some original, some copied =>
      reached.next == heap.next + 3 && cls.metaclass == some ⟨heap.next + 1⟩ &&
        lookup original (key "__qualname__") == some (.atom (key "K")) &&
        lookup copied.entries (key "__qualname__") == none &&
        lookup copied.entries (key "__firstlineno__") == some (.atom (.int 17)) &&
        lookup copied.entries (key "__static_attributes__") == some .emptyTuple &&
        cls.attributes.lookup "b" == some (.int 7)
    | _, _ => false
  | _ => false

#guard match runPrefixWith (∅ : CodeRows) directNewGlobals .stock 16
    (preparedBridgeStart [("b", .name "a"), ("late", .name "absent")]) with
  | (_, .finished reached (.error (.nameError "absent"))) =>
    let lookup := Core.Module.Dictionary.namespaceLookup
    let key := Class.Prepared.key
    match reached.project.namespaceDictionaryEntries? ⟨heap.next⟩ with
    | some entries => reached.next == heap.next + 2 && lookup entries (key "b") == some (.atom (.int 7)) &&
        lookup entries (key "__static_attributes__") == none
    | none => false
  | _ => false

private def classPrepareRows : CodeRows := (∅ : CodeRows).insert prepareRef.key
  ⟨prepareLayout, {
    parameters := ⟨[.local ⟨0, by decide⟩, .local ⟨1, by decide⟩, .local ⟨2, by decide⟩], by decide⟩
    body := prepareBody }⟩

private def classPrepareMeta : State :=
  let plan := { metaclassPlan "M" (some "type") none with
    hooks := [⟨.prepare, prepareRef, some "kwargs", [], ["name", "bases"], false, true⟩] }
  .running ⟨heap, frame⟩ (.defineClass output plan (.storeGlobal "M" (.read output) (.ret (.literal .none)))) []

private def classPrepareHeader (keyword : String) : Closure.Executor.ClassPrepare.Header callerLayout :=
  ⟨"C", [(keyword, .atom (.int 5)), ("metaclass", .name (.global "M"))]⟩

#guard match runPrefixWith classPrepareRows typeGlobals .stock 12 classPrepareMeta with
  | (_, .finished before (.ok .none)) =>
    match runClassPrepare classPrepareRows typeGlobals .stock frame (classPrepareHeader "x") 24 before with
    | (.enter (.function function) :: _, .reached after invocation object) =>
      function.code == prepareRef && invocation.binding.selected.identity.address == heap.next &&
        after.next == before.next + 2 &&
        after.dictionaryEntries? object == some [(Class.Prepared.key "a", .int 1)]
    | _ => false
  | _ => false

#guard match runPrefixWith classPrepareRows typeGlobals .stock 12 classPrepareMeta with
  | (_, .finished before (.ok .none)) =>
    match runClassPrepare classPrepareRows typeGlobals .stock frame (classPrepareHeader "name") 24 before with
    | ([], .failed after (.defined error)) =>
      after.next == before.next && error == Class.typeError "M.__prepare__() got multiple values for argument 'name'"
    | _ => false
  | _ => false

private def classNewRef : CodeRef := ⟨3, ⟨4, 0, 0⟩⟩

private def classNewRows : CodeRows := (∅ : CodeRows).insert classNewRef.key
  ⟨⟨4, 0, 0⟩, {
    parameters := ⟨[.local 0, .local 1, .local 2, .local 3], by decide⟩
    body := .ret (.literal (.int 7)) }⟩

private def classNewMeta : State :=
  let plan := { metaclassPlan "M" (some "type") none with
    hooks := [⟨.allocate, classNewRef, none, [], ["cls", "name", "bases", "space"], false, true⟩] }
  let before := preparation.allocate heap (.dictionaryData [])
  .running ⟨before, frame⟩ (.defineClass output plan (.ret (.read output))) []

#guard match runPrefixWith classNewRows typeGlobals .stock 12 classNewMeta with
  | (_, .finished before (.ok (.linkedClass cls))) =>
    match runClassNew classNewRows typeGlobals frame ⟨"C", cls, ⟨heap.next⟩, []⟩ 24 before with
    | (.enter (.function fn) :: _, .returned after (.int 7) .foreignScalar) =>
      fn.code == classNewRef && after.next == before.next
    | _ => false
  | _ => false

-- A stale wrapper snapshot must not call code, even if its row remains linked.
#guard match runPrefixWith classNewRows typeGlobals .stock 12 classNewMeta with
  | (_, .finished before (.ok (.linkedClass cls))) =>
    let updated := { cls with attributes := [("__new__", .int 7)] }
    if within : cls.identity.address < before.next then
      let shadowed := before.bind cls.identity (.linkedClass updated) within
      match runClassNew classNewRows typeGlobals frame ⟨"C", cls, ⟨heap.next⟩, []⟩ 24 shadowed with
      | ([], .failed after .unsupportedClass) => after.next == shadowed.next
      | _ => false
    else false
  | _ => false

private def classInitRows : CodeRows := (∅ : CodeRows).insert classNewRef.key
  ⟨⟨4, 0, 0⟩, {
    parameters := ⟨[.local 0, .local 1, .local 2, .local 3], by decide⟩
    body := .ret (.literal .none) }⟩

private def classInitStart : State :=
  let plan := { metaclassPlan "M" (some "type") none with
    hooks := [⟨.initialize, classNewRef, none, [], [], false, true⟩] }
  let key := Class.Prepared.key
  let before := preparation.allocate heap (.dictionaryData [(key "__module__", key "fixture")])
  let call : Closure.Executor.ExplicitTypeNew callerLayout :=
    ⟨.global "type", .global "M", .global "name", .global "bases", .global "namespace"⟩
  let body : Class.Prepared.Plan := ⟨"K", 17, []⟩
  .running ⟨before, frame⟩ (.defineClass output plan (.storeGlobal "M" (.read output)
    (.store output (.preparedClassBody (.global "namespace") body) (.ret (.explicitTypeNew call))))) []

#guard match runPrefixWith classInitRows directNewGlobals .stock 12 classInitStart with
  | (_, .finished before (.ok (.linkedClass allocated))) =>
    match before.project.lookupGlobal directNewGlobals "M" with
    | some (.linkedClass selected) =>
      let input : Closure.Executor.ClassNew.Input := ⟨"K", selected, ⟨heap.next⟩, []⟩
      match runClassInit classInitRows directNewGlobals frame input (.linkedClass allocated) 24 before,
          runClassInit (∅ : CodeRows) directNewGlobals frame input (.int 7) 0 before with
      | (.enter (.function fn) :: _, .completed after (.linkedClass returned) .initialized),
          ([], .completed skipped (.int 7) .skippedForeign) =>
        fn.code == classNewRef && returned.identity == allocated.identity &&
        after.next == before.next && skipped.next == before.next
      | _, _ => false
    | _ => false
  | _ => false

private def ownedStoreStart (before : HeapTable) (allocated : LinkedClass) (field : String) : State :=
  let receiver := Closure.Executor.Operand.literal (.linkedClass allocated)
  .running ⟨before, frame⟩ (.mutate (.storeAttribute receiver field (.literal (.int 3)))
    (.ret (.readReceiverAttribute receiver field))) []

example (fuel : Nat) (before : HeapTable) (allocated : LinkedClass) (field : String) :
    let source := ownedStoreStart before allocated field
    let reached := runPrefixWith classInitRows directNewGlobals .stock fuel source
    (reached.1, reached.2.project) = Closure.Executor.runPrefixWith classInitRows.project
      directNewGlobals .stock fuel source.project :=
  runPrefixWith_project classInitRows directNewGlobals .stock fuel (ownedStoreStart before allocated field)

#guard match runPrefixWith classInitRows directNewGlobals .stock 16 classInitStart with
  | (_, .finished before (.ok (.linkedClass allocated))) =>
    match runPrefixWith classInitRows directNewGlobals .stock 16 (ownedStoreStart before allocated "c"),
        runPrefixWith classInitRows directNewGlobals .stock 16 (ownedStoreStart before allocated "mro") with
    | (_, .finished after (.ok (.int 3))), (_, .faulted rejected _ .unsupportedClass) =>
      let object := ⟨heap.next⟩
      after.next == before.next && rejected.next == before.next &&
        after.project.namespaceDictionaryEntries? object == before.project.namespaceDictionaryEntries? object &&
        (match Class.Heap.liveClassDefinition after.project allocated with
         | some live => live.identity == allocated.identity && Class.ownedField live "c" == some (.int 3)
         | none => false)
    | _, _ => false
  | _ => false

private abbrev protectedLocalLayout : Layout := ⟨1, 0, 0⟩

private def protectedLocalStart (base : Option (Closure.Executor.Operand protectedLocalLayout))
    (catches : Bool) (expand := false) (heap := HeapTable.empty)
    (assignments : Class.Assignments protectedLocalLayout := [("x", .literal (.int 7))]) : State :=
  let before : Frame protectedLocalLayout := ⟨fun _ => some (.int 5), Fin.elim0, Fin.elim0⟩
  let handlers := if catches then [⟨none, [.assert (.read (.local 0))]⟩] else []
  .running ⟨heap, before⟩
    (.tryClass 0 ⟨"Kid", base, assignments, expand⟩
      ⟨[], handlers, []⟩ (.ret (.read (.local 0)))) []

private def protectedLocalGlobals : Closure.Executor.GlobalLookup :=
  fun name => if name == "__name__" then some (.text (Core.Text.ofString "local_class")) else none

example (base : Option (Closure.Executor.Operand protectedLocalLayout)) (catches expand : Bool)
    (heap : HeapTable) (fuel : Nat) :
    let source := protectedLocalStart base catches expand heap
    let reached := runPrefixWith ∅ protectedLocalGlobals .stock fuel source
    (reached.1, reached.2.project) =
      Silmaril.Languages.Python.Core.Closure.Executor.runPrefixWith
        ((∅ : CodeRows).project) protectedLocalGlobals .stock fuel source.project :=
  runPrefixWith_project (∅ : CodeRows) protectedLocalGlobals .stock fuel
    (protectedLocalStart base catches expand heap)

#guard match runPrefixWith ∅ protectedLocalGlobals .stock 8 (protectedLocalStart none true) with
  | (_, .finished reached (.ok (.linkedClass value))) =>
    reached.next == 1 && value.identity.address == 0 && Class.ownedField value "x" == some (.int 7)
  | _ => false

#guard match runPrefixWith ∅ protectedLocalGlobals .stock 8 (protectedLocalStart (some (.readGlobal "missing")) true) with
  | (_, .finished reached (.ok (.int 5))) => reached.next == 0
  | _ => false

#guard match runPrefixWith ∅ protectedLocalGlobals .stock 1 (protectedLocalStart (some (.readGlobal "missing")) false) with
  | ([], .delivering reached [] (.error (.nameError "missing"))) => reached.next == 0
  | _ => false

#guard match runPrefixWith ∅ protectedLocalGlobals .stock 8
    (protectedLocalStart (some (.literal (.stockBuiltin .int))) true) with
  | ([.fault .unsupportedClass], .faulted reached [] .unsupportedClass) => reached.next == 0
  | _ => false

#guard match runPrefixWith ∅ protectedLocalGlobals .stock 8
    (protectedLocalStart (some (.literal (.tuple []))) false true) with
  | (_, .finished reached (.ok (.linkedClass value))) => reached.next == 1 && value.base.isNone
  | _ => false

#guard
  let items : List Core.Module.TupleDispatch.Element := [.int 4, .int 5]
  let (tuple, heap) := Dispatch.packPositionals HeapTable.empty (.flat items)
  match runPrefixWith ∅ protectedLocalGlobals .stock 8
      (protectedLocalStart (some (.literal tuple)) true true heap) with
  | ([.fault .unsupportedClass], .faulted reached [] .unsupportedClass) =>
    reached.next == heap.next && reached.project.flatTupleContents? tuple == some items
  | _ => false

private def singletonClassBaseStart (base : ClassReference) (catches : Bool)
    (late : Class.Assignments protectedLocalLayout) : State :=
  let (tuple, heap) := Dispatch.packPositionals HeapTable.empty (.mixed (.classRef base) [])
  protectedLocalStart (some (.literal tuple)) catches true heap
    ([("tag", .literal (.int 7)), ("copied", .namespaceName "tag")] ++ late)

example (base : ClassReference) (catches : Bool) (late : Class.Assignments protectedLocalLayout) :
    let source := singletonClassBaseStart base catches late
    (advanceWith ∅ protectedLocalGlobals .stock source).map Transition.project =
      Closure.Executor.advanceWith ((∅ : CodeRows).project) protectedLocalGlobals .stock source.project :=
  advanceWith_project ∅ protectedLocalGlobals .stock _

example (base : ClassReference) (catches : Bool) (late : Class.Assignments protectedLocalLayout) (fuel : Nat) :
    let source := singletonClassBaseStart base catches late
    let result := runPrefixWith ∅ protectedLocalGlobals .stock fuel source
    (result.1, result.2.project) = Closure.Executor.runPrefixWith
      ((∅ : CodeRows).project) protectedLocalGlobals .stock fuel source.project :=
  runPrefixWith_project ∅ protectedLocalGlobals .stock fuel _

private def ineligibleNativeBases : List (ClassReference × String) :=
  [(.generator, "generator"), (.builtinFunction, "builtin_function_or_method"),
    (.traceback, "traceback"), (.code, "code"), (.frame, "frame"), (.method, "method"), (.slice, "slice"),
    (.cell, "cell")]

#guard ineligibleNativeBases.all fun (base, name) =>
  match runPrefixWith ∅ protectedLocalGlobals .stock 1 (singletonClassBaseStart base false []) with
  | ([], .delivering reached [] (.error (.raisedInstance (.message .typeError message)))) =>
    message == Core.Text.ofString s!"type '{name}' is not an acceptable base type" && reached.next == 1
  | _ => false

#guard ineligibleNativeBases.all fun (base, _) =>
  match runPrefixWith ∅ protectedLocalGlobals .stock 1
      (singletonClassBaseStart base false [("late", .namespaceName "missing")]) with
  | ([], .delivering reached [] (.error (.nameError "missing"))) => reached.next == 1
  | _ => false

#guard ineligibleNativeBases.all fun (base, _) =>
  match runPrefixWith ∅ protectedLocalGlobals .stock 8 (singletonClassBaseStart base true []) with
  | (_, .finished reached (.ok (.int 5))) =>
    reached.next == 1 && match reached.project.contents 0 with
    | some (.collectedTuple tuple) => reached.project.hasCollectedTuple tuple && tuple.first == .classRef base
    | _ => false
  | _ => false

private def collectorBase : LinkedClass :=
  { identity := ⟨0⟩, name := "Base", moduleName := Core.Text.ofString "local_class", base := none,
    attributes := [] }

private def collectorCode : CodeRef := ⟨98, protectedLocalLayout⟩

private def collectorRows : CodeRows :=
  (∅ : CodeRows).insert collectorCode.key ⟨protectedLocalLayout, {
    parameters := ⟨[.local 0], by decide⟩
    body := .tryClass 0 ⟨"Kid", some (.read (.local 0)), [], true⟩
      ⟨[], [⟨none, []⟩], []⟩ (.ret (.read (.local 0)))
    collectPositionals := true }⟩

private def collectorStart (arguments : List Value) (current : HeapTable) : State :=
  let before : Frame protectedLocalLayout := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  .running ⟨current, before⟩ (.call (.local 0) (.closure collectorCode Fin.elim0)
    (arguments.map Closure.Executor.Operand.literal) (.ret (.read (.local 0)))) []

example (arguments : List Value) (current : HeapTable) :
    (advanceWith collectorRows protectedLocalGlobals .stock (collectorStart arguments current)).map
      Transition.project = Closure.Executor.advanceWith collectorRows.project protectedLocalGlobals
        .stock (collectorStart arguments current).project :=
  advanceWith_project collectorRows protectedLocalGlobals .stock _

example (arguments : List Value) (current : HeapTable) (fuel : Nat) :
    let start := collectorStart arguments current
    let result := runPrefixWith collectorRows protectedLocalGlobals .stock fuel start
    (result.1, result.2.project) = Closure.Executor.runPrefixWith collectorRows.project
      protectedLocalGlobals .stock fuel start.project :=
  runPrefixWith_project collectorRows protectedLocalGlobals .stock fuel _

#guard
  let base := collectorBase
  let current := (HeapTable.empty.reserve 1).bind base.identity (.linkedClass base) (by decide)
  match runPrefixWith collectorRows protectedLocalGlobals .stock 16
    (collectorStart [.linkedClass base] current) with
  | (_, .finished reached (.ok (.linkedClass child))) =>
    reached.next == 3 && child.base == some base.identity &&
    match reached.project.lookup ⟨1⟩ with
    | some (some (.collectedTuple tuple)) =>
      tuple.identity.address == 1 && tuple.first == .classRef (.linked base.identity) && tuple.rest.isEmpty
    | _ => false
  | _ => false

#guard
  match runPrefixWith collectorRows protectedLocalGlobals .stock 16
    (collectorStart [.stockBuiltin .int, .stockBuiltin .float] HeapTable.empty) with
  | (_, .finished reached (.ok (.collectedTuple tuple))) =>
    reached.next == 1 && reached.project.hasCollectedTuple tuple &&
      tuple.first == .classRef .int && tuple.rest == [.classRef .float]
  | _ => false

#guard
  let (tuple, heap) := Dispatch.packPositionals HeapTable.empty
    (.mixed (.classRef .float) [.classRef .int])
  match runPrefixWith ∅ protectedLocalGlobals .stock 1
      (protectedLocalStart (some (.literal tuple)) false true heap) with
  | ([], .delivering reached [] (.error (.raisedInstance (.message .typeError message)))) =>
    message == Core.Text.ofString "multiple bases have instance lay-out conflict" && reached.next == 1
  | _ => false

#guard
  let (tuple, heap) := Dispatch.packPositionals HeapTable.empty
    (.mixed (.classRef .int) [.classRef .float])
  let fields : Class.Assignments protectedLocalLayout :=
    [("tag", .literal (.int 7)), ("copied", .namespaceName "tag"), ("late", .namespaceName "missing")]
  match runPrefixWith ∅ protectedLocalGlobals .stock 1
      (protectedLocalStart (some (.literal tuple)) false true heap fields) with
  | ([], .delivering reached [] (.error (.nameError "missing"))) => reached.next == 1
  | _ => false

#guard
  let (tuple, heap) := Dispatch.packPositionals HeapTable.empty
    (.mixed (.classRef .int) [.classRef .int])
  match runPrefixWith ∅ protectedLocalGlobals .stock 8
      (protectedLocalStart (some (.literal tuple)) true true heap) with
  | ([.fault .unsupportedClass], .faulted reached [] .unsupportedClass) => reached.next == 1
  | _ => false

#guard
  match runPrefixWith collectorRows protectedLocalGlobals .stock 16
    (collectorStart [.linkedClass collectorBase] HeapTable.empty) with
  | ([.fault .unsupportedTupleElement], .faulted reached [] .unsupportedTupleElement) => reached.next == 0
  | _ => false

#guard
  let base := collectorBase
  let current := (HeapTable.empty.reserve 1).bind base.identity (.linkedClass base) (by decide)
  let mismatched := { base with name := "other" }
  match runPrefixWith collectorRows protectedLocalGlobals .stock 16
    (collectorStart [.linkedClass mismatched] current) with
  | ([.fault .unsupportedTupleElement], .faulted reached [] .unsupportedTupleElement) => reached.next == 1
  | _ => false

#guard
  let copy : CopiedClassNamespace := ⟨Core.Text.ofString "Base", [], []⟩
  let base := { collectorBase with copiedNamespace := some copy }
  let current := (HeapTable.empty.reserve 1).bind base.identity (.linkedClass base) (by decide)
  let items := Closure.Dispatch.Positionals.mixed (.classRef (.linked base.identity))
    [.scalar (.bool false), .classRef (.linked base.identity)]
  let (value, packed) := Dispatch.packPositionals current items
  let live := { base with copiedNamespace := some { copy with ownedWrites := [("tag", .int 7)] } }
  match packed.write base.identity (.linkedClass live), value with
  | some reached, .collectedTuple tuple =>
    match Closure.Dispatch.readCollectedTuple reached.project tuple with
    | some [.linkedClass first, .bool false, .linkedClass last] =>
      reached.next == 2 && first.identity == base.identity && last.identity == base.identity &&
        Class.ownedField first "tag" == some (.int 7) && Class.ownedField last "tag" == some (.int 7)
    | _ => false
  | _, _ => false

private def nativeRejectionStart (builtin : StockBuiltin) (reraises : Bool) : State :=
  let current := (HeapTable.empty.writeGlobal "target" (.stockBuiltin builtin)).writeGlobal
    "Filter" (.exceptionClass .typeError)
  let localFrame : Frame protectedLocalLayout := ⟨fun _ => some (.int 5), Fin.elim0, Fin.elim0⟩
  let handler := if reraises then [.reraise] else [.store (.local 0) (.literal (.int 8))]
  .running ⟨current, localFrame⟩
    (.tryCall (.readGlobal "target") ⟨[.assert (.literal (.bool false))],
      [⟨some (.named (.global "Filter")), handler⟩], [.assert (.literal (.bool false))]⟩
      (.ret (.read (.local 0)))) []

example (builtin : StockBuiltin) (reraises : Bool) :=
  advanceWith_project ∅ Closure.Executor.emptyGlobals .stock (nativeRejectionStart builtin reraises)

example (builtin : StockBuiltin) (reraises : Bool) (fuel : Nat) :=
  runPrefixWith_project ∅ Closure.Executor.emptyGlobals .stock fuel (nativeRejectionStart builtin reraises)

#guard match runPrefix ∅ 8 (nativeRejectionStart .generatorType false) with
  | ([.resume (.error (.raisedInstance (.message .typeError message))), .complete (.ok (.int 8))],
      .finished reached (.ok (.int 8))) =>
    reached.next == 0 && message == Core.Text.ofString "cannot create 'generator' instances" &&
      match reached.project.lookupGlobal Closure.Executor.emptyGlobals "target" with
      | some (.stockBuiltin .generatorType) => true
      | _ => false
  | _ => false

#guard match runPrefix ∅ 8 (nativeRejectionStart .builtinFunctionType true) with
  | ([.resume (.error (.raisedInstance (.message .typeError first))),
      .complete (.error (.raisedInstance (.message .typeError last)))],
      .finished reached (.error (.raisedInstance (.message .typeError final)))) =>
    reached.next == 0 && first == last && last == final &&
      final == Core.Text.ofString "cannot create 'builtin_function_or_method' instances"
  | _ => false

#guard
  ([(.tracebackType, "traceback() missing required argument 'tb_next' (pos 1)"),
    (.functionType, "function() missing required argument 'code' (pos 1)"),
    (.methodType, "method expected 2 arguments, got 0")] : List (StockBuiltin × String)).all fun (kind, text) =>
    match kind.nullaryInstantiationError?, runPrefix ∅ 8 (nativeRejectionStart kind true) with
    | none, ([.resume (.error (.raisedInstance (.message .typeError first))),
        .complete (.error (.raisedInstance (.message .typeError last)))],
        .finished reached (.error (.raisedInstance (.message .typeError final)))) =>
      reached.next == 0 && first == last && last == final && final == Core.Text.ofString text
    | _, _ => false

#guard match StockBuiltin.frameType.nullarySignatureError?, runPrefix ∅ 8 (nativeRejectionStart .frameType false) with
  | none, ([.resume (.error (.raisedInstance (.message .typeError message))), .complete (.ok (.int 8))],
      .finished reached (.ok (.int 8))) =>
    reached.next == 0 && message == Core.Text.ofString "cannot create 'frame' instances"
  | _, _ => false

#guard match runPrefix ∅ 8 (nativeRejectionStart .cellType false) with
  | ([.resume (.ok (.closureCell identity)), .complete (.error .assertionError)],
      .finished reached (.error .assertionError)) =>
    identity.address == 0 && reached.next == 1 &&
      match reached.project.lookup identity with | some none => true | _ => false
  | _ => false

#guard
  let captured := (HeapTable.empty.reserve 1).bind ⟨0⟩ (.int 5) (by decide)
  let localFrame : Frame protectedLocalLayout := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  let target : Closure.Executor.Operand protectedLocalLayout := .literal (.stockBuiltin .cellType)
  let start := State.running ⟨captured, localFrame⟩
    (.invoke target [] (some (.store (.local 0),
      .invoke target [] (some (.discard, .ret (.read (.local 0))))))) []
  match runPrefix ∅ 12 start with
  | (_, .finished reached (.ok (.closureCell first))) =>
    first.address == 1 && reached.next == 3 &&
      match reached.project.lookup ⟨0⟩, reached.project.lookup first, reached.project.lookup ⟨2⟩ with
      | some (some (.int 5)), some none, some none => true
      | _, _, _ => false
  | _ => false

#guard
  match runPrefix ∅ 8 (nativeRejectionStart .codeType false) with
  | ([.fault .unsupportedPreparedCall], .faulted reached [_] .unsupportedPreparedCall) => reached.next == 0
  | _ => false

-- Out-of-profile arity is an executor fault, but keeps the reached operand allocation.
#guard
  let localFrame : Frame protectedLocalLayout := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  let start := State.running ⟨HeapTable.empty, localFrame⟩
    (.invoke (.literal (.stockBuiltin .cellType)) [.dictionaryDisplay []] none) []
  match runPrefix ∅ 8 start with
  | ([.fault .unsupportedPreparedCall], .faulted reached [] .unsupportedPreparedCall) =>
    reached.next == 1 && (reached.project.dictionaryEntries? ⟨0⟩).isSome
  | _ => false

end Silmaril.Languages.Python.Core.Closure.Finite.Executor
