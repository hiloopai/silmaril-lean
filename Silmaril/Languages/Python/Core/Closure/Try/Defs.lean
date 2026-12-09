module

public import Silmaril.Languages.Python.Core.Closure.Exception.Defs

/-! # Checked same-frame try/except suites -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Try

inductive Action (layout : Layout) (operand : Type) where
  | store (destination : Slot layout) (value : operand)
  | discard (value : operand)
  | storeAttribute (receiver : operand) (name : String) (value : operand)
  | assert (test : operand) (message : Option operand := none)
  /-- Separate from the older text-message profile. -/
  | assertIntegerMessage (tests : List operand) (message : operand)
  | assertConjunction (tests : List operand) (message : operand)
  | reraise

inductive Filter (read : Type) where
  | named (name : read)
  | tuple (names : List read)

structure Handler (layout : Layout) (operand read : Type) where
  filter : Option (Filter read)
  body : List (Action layout operand)

structure Plan (layout : Layout) (operand read : Type) where
  body : List (Action layout operand)
  handlers : List (Handler layout operand read)
  otherwise : List (Action layout operand)

structure Operations (layout : Layout) (environment operand read : Type) where
  eval : environment → operand → EStateM.Result Failure environment Value
  readName : environment → read → Except Failure Value
  heap : environment → Heap
  write : environment → Slot layout → Value → Except Failure environment
  acquireIteration : environment → Value → EStateM.Result Failure environment Value :=
    fun env _ => .error .unsupportedPreparedCall env
  nextIteration : environment → Value → EStateM.Result Failure environment (Option Value) :=
    fun env _ => .error .unsupportedPreparedCall env

structure Outcome (environment : Type) where
  reached : environment
  completion : Except Failure Unit

def Outcome.map {first second : Type} (project : first → second) (outcome : Outcome first) :
    Outcome second :=
  ⟨project outcome.reached, outcome.completion⟩

variable {layout : Layout} {environment operand read : Type}

/-- Project both success and failure with their reached state. -/
def mapReached {first second α : Type} (project : first → second) :
    EStateM.Result Failure first α → EStateM.Result Failure second α
  | .ok value reached => .ok value (project reached)
  | .error failure reached => .error failure (project reached)

def assertionFailure (eval : environment → operand → EStateM.Result Failure environment Value)
    (heap : environment → Heap) (before : environment) : Option operand → EStateM.Result Failure environment Unit
  | none => .error (.defined .assertionError) before
  | some message =>
    match eval before message with
    | .ok (.text text) reached => .error (.defined (.raisedInstance (.message .assertionError text))) reached
    | .ok (.bytes contents) reached => .error (.defined (.raisedInstance (.assertionBytes contents))) reached
    | .ok (.listPairTuple tuple) reached => .error (.defined (.raisedInstance (.assertionListTuple tuple))) reached
    | .ok (.assertionTuple tuple) reached =>
      if (heap reached).hasAssertionTuple tuple then
        .error (.defined (.raisedInstance (.assertionObjectTuple tuple))) reached
      else .error .unsupportedAssertionMessage reached
    | .ok (.flatList list) reached =>
      if ((heap reached).flatListContents? list).isSome then
        .error (.defined (.raisedInstance (.assertionList ⟨list.address⟩))) reached
      else .error .unsupportedAssertionMessage reached
    | .ok _ reached => .error .unsupportedAssertionMessage reached
    | .error failure reached => .error failure reached

/-- The first false test reads the message in the state reached by that test,
without reading any remaining tests. Errors never read the message. -/
def integerMessageStep (eval : environment → operand → EStateM.Result Failure environment Value)
    (heap : environment → Heap) (message : operand) : environment → List operand →
    EStateM.Result Failure environment Unit
  | before, [] => .ok () before
  | before, test :: rest =>
    match eval before test with
    | .ok value reached =>
      if value.truth (heap reached) then integerMessageStep eval heap message reached rest
      else
        match eval reached message with
        | .ok (.int argument) after => .error (.defined (.raisedInstance (.assertionScalar (.int argument)))) after
        | .ok _ after => .error .unsupportedAssertionMessage after
        | .error failure after => .error failure after
    | .error failure reached => .error failure reached

/-- Read each test once, and evaluate the message only at the first false test. -/
def conjunctionStep (eval : environment → operand → EStateM.Result Failure environment Value)
    (heap : environment → Heap) (message : operand) : environment → List operand →
    EStateM.Result Failure environment Unit
  | before, [] => .ok () before
  | before, test :: rest =>
    match eval before test with
    | .ok value reached =>
      if value.truth (heap reached) then conjunctionStep eval heap message reached rest
      else assertionFailure eval heap reached (some message)
    | .error failure reached => .error failure reached

def step (ops : Operations layout environment operand read) (active : Option RuntimeError)
    (before : environment) : Action layout operand → EStateM.Result Failure environment Unit
  | .store destination source =>
    match ops.eval before source with
    | .ok value reached =>
      match ops.write reached destination value with
      | .ok next => .ok () next
      | .error failure => .error failure reached
    | .error failure reached => .error failure reached
  | .discard operand =>
    match ops.eval before operand with
    | .ok _ reached => .ok () reached
    | .error failure reached => .error failure reached
  | .storeAttribute receiver name source =>
    match ops.eval before source with
    | .ok _ afterSource =>
      match ops.eval afterSource receiver with
      | .ok target reached => .error (target.rejectStockAttributeStore (ops.heap reached) name) reached
      | .error failure reached => .error failure reached
    | .error failure reached => .error failure reached
  | .assert test message =>
    match ops.eval before test with
    | .ok value reached =>
      if value.truth (ops.heap reached) then .ok () reached
      else assertionFailure ops.eval ops.heap reached message
    | .error failure reached => .error failure reached
  | .assertIntegerMessage tests message => integerMessageStep ops.eval ops.heap message before tests
  | .assertConjunction tests message => conjunctionStep ops.eval ops.heap message before tests
  | .reraise => .error (.defined (active.getD .noActiveException)) before

/-- Successful writes settle before the next action. The failed action's
reached environment remains available to the handler in the same frame. -/
def runSuite (ops : Operations layout environment operand read) (active : Option RuntimeError) :
    environment → List (Action layout operand) → Outcome environment
  | before, [] => ⟨before, .ok ()⟩
  | before, action :: rest =>
    match step ops active before action with
    | .ok _ reached => runSuite ops active reached rest
    | .error failure reached => ⟨reached, .error failure⟩

def checkedClass (value : Value) : Except Failure ExceptionClass :=
  (Exception.handlerClass value).checked.mapError
    (fun failure => failure.elim .unsupportedHandlerFilter .defined)

/-- In a tuple filter all names are read before validation begins. Every
element is validated before ancestry matching can select the handler. -/
def matchFilter (load : read → Except Failure Value) (actual : ExceptionClass) :
    Filter read → Except Failure Bool
  | .named name => do
    let expected ← (load name).bind checkedClass
    return decide (expected.catches actual)
  | .tuple names => (names.mapM load).bind fun values =>
    (values.mapM checkedClass).map fun classes => classes.any fun expected => decide (expected.catches actual)

def selectHandler (load : read → Except Failure Value) (actual : ExceptionClass) :
    List (Handler layout operand read) → Except Failure (Option (List (Action layout operand)))
  | [] => .ok none
  | ⟨none, body⟩ :: _ => .ok (some body)
  | ⟨some filter, body⟩ :: rest => do
    if ← matchFilter load actual filter then .ok (some body)
    else selectHandler load actual rest

/-- A selected handler receives the exact pending error. Its own completion
leaves the handler list. Profile failures never enter the Python handlers. -/
def settle (ops : Operations layout environment operand read) (plan : Plan layout operand read)
    (protectedSuite : Outcome environment) : Outcome environment :=
  match protectedSuite.completion with
  | .ok () => runSuite ops none protectedSuite.reached plan.otherwise
  | .error (.defined pending) =>
    match selectHandler (ops.readName protectedSuite.reached) pending.classify plan.handlers with
    | .ok (some selected) => runSuite ops (some pending) protectedSuite.reached selected
    | .ok none => protectedSuite
    | .error failure => ⟨protectedSuite.reached, .error failure⟩
  | .error _ => protectedSuite

def run (ops : Operations layout environment operand read) (before : environment)
    (plan : Plan layout operand read) : Outcome environment :=
  settle ops plan (runSuite ops none before plan.body)

/-- A leading discarded call is executed by the ordinary dispatcher. Only
an actual delivered Python exception goes to the handlers. -/
def afterCall (ops : Operations layout environment operand read) (before : environment)
    (plan : Plan layout operand read) (result : Except RuntimeError Value) : Outcome environment :=
  match result with
  | .ok _ => run ops before plan
  | .error pending => settle ops plan ⟨before, .error (.defined pending)⟩

/-- Settle a leading protected operation with a destination in this frame.
The protected suffix sees the new binding only on success. A failure keeps
its reached environment and only a defined exception can select a handler. -/
def afterStore (ops : Operations layout environment operand read) (destination : Slot layout)
    (plan : Plan layout operand read) (result : EStateM.Result Failure environment Value) : Outcome environment :=
  match result with
  | .error failure reached => settle ops plan ⟨reached, .error failure⟩
  | .ok value reached =>
    match ops.write reached destination value with
    | .ok bound => run ops bound plan
    | .error failure => settle ops plan ⟨reached, .error failure⟩

end Silmaril.Languages.Python.Core.Closure.Try
