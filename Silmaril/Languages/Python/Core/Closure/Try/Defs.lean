module

public import Silmaril.Languages.Python.Core.Closure.Exception.Defs

/-! # Checked same-frame try/except suites -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Try

inductive Action (layout : Layout) (operand : Type) where
  | store (destination : Slot layout) (value : operand)
  | storeAttribute (receiver : operand) (name : String) (value : operand)
  | assert (test : operand) (message : Option operand := none)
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
  eval : environment → operand → Except Failure Value
  readName : environment → read → Except Failure Value
  heap : environment → Heap
  write : environment → Slot layout → Value → Except Failure environment

structure Outcome (environment : Type) where
  reached : environment
  completion : Except Failure Unit

def Outcome.map {first second : Type} (project : first → second) (outcome : Outcome first) :
    Outcome second :=
  ⟨project outcome.reached, outcome.completion⟩

variable {layout : Layout} {environment operand read : Type}

def assertionFailure (eval : operand → Except Failure Value) : Option operand → Failure
  | none => .defined .assertionError
  | some message =>
    match eval message with
    | .ok (.text text) => .defined (.raisedInstance (.message .assertionError text))
    | .ok _ => .unsupportedAssertionMessage
    | .error failure => failure

def step (ops : Operations layout environment operand read) (active : Option RuntimeError)
    (before : environment) : Action layout operand → Except Failure environment
  | .store destination source => (ops.eval before source).bind (ops.write before destination)
  | .storeAttribute receiver name source =>
    (ops.eval before source).bind fun _ =>
      (ops.eval before receiver).bind fun target =>
        .error (target.rejectStockAttributeStore (ops.heap before) name)
  | .assert test message =>
    (ops.eval before test).bind fun value =>
      if value.truth (ops.heap before) then .ok before
      else .error (assertionFailure (ops.eval before) message)
  | .reraise => .error (.defined (active.getD .noActiveException))

/-- Successful writes settle before the next action. The failed action's
environment remains available to the handler in the same frame. -/
def runSuite (ops : Operations layout environment operand read) (active : Option RuntimeError) :
    environment → List (Action layout operand) → Outcome environment
  | before, [] => ⟨before, .ok ()⟩
  | before, action :: rest =>
    match step ops active before action with
    | .ok reached => runSuite ops active reached rest
    | .error failure => ⟨before, .error failure⟩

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
def run (ops : Operations layout environment operand read) (before : environment)
    (plan : Plan layout operand read) : Outcome environment :=
  let protectedSuite := runSuite ops none before plan.body
  match protectedSuite.completion with
  | .ok () => runSuite ops none protectedSuite.reached plan.otherwise
  | .error (.defined pending) =>
    match selectHandler (ops.readName protectedSuite.reached) pending.classify plan.handlers with
    | .ok (some selected) => runSuite ops (some pending) protectedSuite.reached selected
    | .ok none => protectedSuite
    | .error failure => ⟨protectedSuite.reached, .error failure⟩
  | .error _ => protectedSuite

end Silmaril.Languages.Python.Core.Closure.Try
