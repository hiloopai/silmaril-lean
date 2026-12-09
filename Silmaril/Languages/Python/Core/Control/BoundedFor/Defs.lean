module

/-! Small-step continuations for bounded iteration, live guards and
protected suites. A client supplies the scalar operations and the
classification of errors that a Python program can deliver. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Control.BoundedFor

inductive Suite (target atom test : Type) where
  | done
  | step (action : atom) (next : Suite target atom test)
  | choose (condition : test) (yes no next : Suite target atom test)
  | each (binding : target) (items : List Int) (body otherwise next : Suite target atom test)
  | while_ (condition : test) (body otherwise next : Suite target atom test)
  | protect (body cleanup next : Suite target atom test)
  | recover (filter : target) (body handler otherwise next : Suite target atom test)
  | break_
  | continue_
  | reraise

inductive Completion (error : Type) where
  | normal
  | break_
  | continue_
  | failure (reason : error)

def Completion.afterFinally {error : Type} (pending : Completion error) : Completion error → Completion error
  | .normal => pending
  | current => current

def Completion.refusal? {error : Type} (deliverable : error → Bool) : Completion error → Option error
  | .failure reason => if deliverable reason then none else some reason
  | _ => none

inductive Frame (target atom test error : Type) where
  | after (next : Suite target atom test)
  /-- Both loop kinds store separate next-iteration and break continuations. -/
  | iteration (again next : Suite target atom test)
  | protecting (cleanup next : Suite target atom test)
  | cleaning (pending : Completion error) (next : Suite target atom test)
  | recovering (filter : target) (handler otherwise next : Suite target atom test)
  | handling (caught : error) (next : Suite target atom test)

structure Cursor (target atom test error : Type) where
  current : Suite target atom test
  stack : List (Frame target atom test error) := []

structure Operations (target atom test state error : Type) where
  bind : state → target → Int → state
  perform : state → atom → Except error state
  decide : state → test → Except error Bool
  matchError : state → error → target → Except error Bool
  deliverable : error → Bool
  inactiveRaise : error
  invalidExit : error

abbrev Result (target atom test state error : Type) :=
  state × Except error (Option (Cursor target atom test error))

def stepTo {target atom test state error : Type} (s : state) (code : Suite target atom test)
    (stack : List (Frame target atom test error)) : Result target atom test state error :=
  (s, .ok (some ⟨code, stack⟩))

/-- Route a completion through the nearest frame that owns it. Structural
unwinding performs no operations. Entering cleanup saves the completion,
not the pre-body state. Model refusals/faults are not Python exceptions. -/
def settle {target atom test state error : Type} (ops : Operations target atom test state error)
    (s : state) : Completion error → List (Frame target atom test error) → Result target atom test state error
  | .normal, [] => (s, .ok none)
  | .failure reason, [] => (s, .error reason)
  | .break_, [] | .continue_, [] => (s, .error ops.invalidExit)
  | current, frame :: rest =>
    match current.refusal? ops.deliverable with
    | some fault => (s, .error fault)
    | none => match frame with
      | .after next => match current with
        | .normal => stepTo s next rest
        | _ => settle ops s current rest
      | .iteration again next => match current with
        | .normal | .continue_ => stepTo s again rest
        | .break_ => stepTo s next rest
        | .failure _ => settle ops s current rest
      | .protecting cleanup next => stepTo s cleanup (.cleaning current next :: rest)
      | .cleaning pending next => match pending.afterFinally current with
        | .normal => stepTo s next rest
        | abrupt => settle ops s abrupt rest
      | .recovering filter handler otherwise next => match current with
        | .normal => stepTo s otherwise (.after next :: rest)
        | .failure reason => match ops.matchError s reason filter with
          | .ok true => stepTo s handler (.handling reason next :: rest)
          | .ok false => settle ops s current rest
          | .error replacement => settle ops s (.failure replacement) rest
        | abrupt => settle ops s abrupt rest
      | .handling _ next => match current with
        | .normal => stepTo s next rest
        | abrupt => settle ops s abrupt rest

def activeException? {target atom test error : Type} : List (Frame target atom test error) → Option error
  | [] => none
  | .cleaning (.failure error) _ :: _ | .handling error _ :: _ => some error
  | _ :: rest => activeException? rest

/-- One reached operation at a time. A completed result has no cursor;
a fault or language error carries the last reached state. -/
def advance {target atom test state error : Type} (ops : Operations target atom test state error)
    (s : state) (cursor : Cursor target atom test error) : Result target atom test state error :=
  let stack := cursor.stack
  match cursor.current with
  | .done => settle ops s .normal stack
  | .step action next => match ops.perform s action with
    | .ok reached => stepTo reached next stack
    | .error failure => settle ops s (.failure failure) stack
  | .choose condition yes no next => match ops.decide s condition with
    | .ok decision => stepTo s (if decision then yes else no) (.after next :: stack)
    | .error failure => settle ops s (.failure failure) stack
  | .each _ [] _ otherwise next => stepTo s otherwise (.after next :: stack)
  | .each binding (value :: items) body otherwise next =>
    stepTo (ops.bind s binding value) body (.iteration (.each binding items body otherwise next) next :: stack)
  | .while_ condition body otherwise next => match ops.decide s condition with
    | .ok false => stepTo s otherwise (.after next :: stack)
    | .ok true => stepTo s body (.iteration (.while_ condition body otherwise next) next :: stack)
    | .error failure => settle ops s (.failure failure) stack
  | .protect body cleanup next => stepTo s body (.protecting cleanup next :: stack)
  | .recover filter body handler otherwise next =>
    stepTo s body (.recovering filter handler otherwise next :: stack)
  | .break_ => settle ops s .break_ stack
  | .continue_ => settle ops s .continue_ stack
  | .reraise => settle ops s (.failure (activeException? stack |>.getD ops.inactiveRaise)) stack

/-- Fuel counts only reached steps. A live cursor, including a cleanup
with its pending completion, is not an exception or a completed exit. -/
def runPrefix {target atom test state error : Type} (ops : Operations target atom test state error) :
    Nat → state → Cursor target atom test error → Result target atom test state error
  | 0, state, cursor => (state, .ok (some cursor))
  | fuel + 1, state, cursor =>
    match advance ops state cursor with
    | (reached, .ok (some next)) => runPrefix ops fuel reached next
    | terminal => terminal

end Silmaril.Languages.Python.Core.Control.BoundedFor
