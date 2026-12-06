module

public import Silmaril.Languages.Python.Core.Closure.Try.Defs

/-! A same-frame protected cursor for `finally` and single bare recovery.
It uses the checked protected-suite
operations for local/cell writes and assertions, and the caller's global
store. A pending return contains the evaluated value, not its operand. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Try.Finally

inductive Destination (layout : Layout) where
  | slot (slot : Slot layout)
  | global (name : String)

inductive Step (layout : Layout) (operand : Type) where
  | action (action : Try.Action layout operand)
  | storeGlobal (name : String) (value : operand)
  | ret (value : operand)
  | parallel (destinations : List (Destination layout)) (values : List operand)
  | branch (test : operand) (yes no : List (Step layout operand))
  | each (destination : Slot layout) (source : operand) (freshList : Bool)
      (body otherwise : List (Step layout operand))
  | while_ (test : operand) (body otherwise : List (Step layout operand))
  /-- A single protected store and an unbound named handler whose only exit is `break`. -/
  | breakOn (destination : Slot layout) (input filter : operand)
  | protect (body cleanup : List (Step layout operand))
  | break_
  | continue_

abbrev Completion := Except RuntimeError (Option Value)

inductive Exit where
  | complete (value : Completion)
  | break_
  | continue_

/-- Preserve the existing closed snapshot profile and a separate live stock
iterator. The live case owns a reference, not a copy of its remaining items. -/
inductive Walk where
  | snapshot (remaining : List Value)
  | live (iterator : Value)

inductive Cursor (layout : Layout) (operand : Type) where
  | inBody (actions cleanup : List (Step layout operand))
  | inCleanup (pending : Completion) (actions : List (Step layout operand))
  | inRecover (actions handler otherwise : List (Step layout operand))
  | inHandler (active : RuntimeError) (actions : List (Step layout operand))
  | inElse (actions : List (Step layout operand))
  | forNext (destination : Slot layout) (remaining : Walk) (body otherwise : List (Step layout operand))
      (outer : Cursor layout operand)
  | forBody (destination : Slot layout) (remaining : Walk) (body otherwise actions : List (Step layout operand))
      (outer : Cursor layout operand)
  | whileTest (test : operand) (body otherwise : List (Step layout operand)) (outer : Cursor layout operand)
  | whileBody (test : operand) (body otherwise actions : List (Step layout operand)) (outer : Cursor layout operand)
  | protectedBody (actions cleanup : List (Step layout operand)) (outer : Cursor layout operand)
  | protectedCleanup (pending : Exit) (actions : List (Step layout operand)) (outer : Cursor layout operand)
  | unwind (pending : Exit) (outer : Cursor layout operand)

variable {layout : Layout} {operand read environment : Type}

abbrev Progress (layout : Layout) (operand : Type) := Sum (Option Value) (Cursor layout operand)

def Cursor.actions : Cursor layout operand → List (Step layout operand)
  | .inBody body _ | .inCleanup _ body | .inRecover body _ _ | .inHandler _ body | .inElse body => body
  | .forBody _ _ _ _ actions _ | .whileBody _ _ _ actions _
  | .protectedBody actions _ _ | .protectedCleanup _ actions _ => actions
  | .forNext .. | .whileTest .. | .unwind .. => []

def Cursor.active? : Cursor layout operand → Option RuntimeError
  | .inCleanup (.error error) _ | .inHandler error _ | .protectedCleanup (.complete (.error error)) _ _ => some error
  | .forNext _ _ _ _ outer | .forBody _ _ _ _ _ outer
  | .whileTest _ _ _ outer | .whileBody _ _ _ _ outer | .protectedBody _ _ outer
  | .protectedCleanup _ _ outer | .unwind _ outer => outer.active?
  | _ => none

def Cursor.resume (cursor : Cursor layout operand) (rest : List (Step layout operand)) : Cursor layout operand :=
  match cursor with
  | .inBody _ cleanup => .inBody rest cleanup
  | .inCleanup pending _ => .inCleanup pending rest
  | .inRecover _ handler otherwise => .inRecover rest handler otherwise
  | .inHandler error _ => .inHandler error rest
  | .inElse _ => .inElse rest
  | .forBody destination remaining body otherwise _ outer => .forBody destination remaining body otherwise rest outer
  | .whileBody test body otherwise _ outer => .whileBody test body otherwise rest outer
  | .protectedBody _ cleanup outer => .protectedBody rest cleanup outer
  | .protectedCleanup pending _ outer => .protectedCleanup pending rest outer
  | .forNext .. | .whileTest .. | .unwind .. => cursor

/-- Normal cleanup restores the original completion. A return or a Python
error from cleanup replaces it. No store is rolled back in either case. -/
def adjudicate (pending : Completion) : Completion → Completion
  | .ok none => pending
  | abrupt => abrupt

def routeExit (cursor : Cursor layout operand) (reached : environment) (exit : Exit) :
    EStateM.Result Failure environment (Progress layout operand) :=
  match cursor with
  | .forBody destination remaining body otherwise _ outer =>
    match exit with
    | .complete (.ok none) | .continue_ => .ok (.inr (.forNext destination remaining body otherwise outer)) reached
    | .break_ => .ok (.inr outer) reached
    | _ => .ok (.inr (.unwind exit outer)) reached
  | .whileBody test body otherwise _ outer =>
    match exit with
    | .complete (.ok none) | .continue_ => .ok (.inr (.whileTest test body otherwise outer)) reached
    | .break_ => .ok (.inr outer) reached
    | _ => .ok (.inr (.unwind exit outer)) reached
  | .forNext _ _ _ _ outer | .whileTest _ _ _ outer => .ok (.inr (.unwind exit outer)) reached
  | .protectedBody _ cleanup outer => .ok (.inr (.protectedCleanup exit cleanup outer)) reached
  | .protectedCleanup pending _ outer =>
    let selected := match exit with | .complete (.ok none) => pending | abrupt => abrupt
    match selected with
    | .complete (.ok none) => .ok (.inr outer) reached
    | _ => .ok (.inr (.unwind selected outer)) reached
  | .unwind _ outer => .ok (.inr (.unwind exit outer)) reached
  | _ => match exit with
    | .break_ | .continue_ => .error .unsupportedExceptionContext reached
    | .complete current => routeRoot cursor reached current
where
  routeRoot (cursor : Cursor layout operand) (reached : environment) (current : Completion) :
      EStateM.Result Failure environment (Progress layout operand) :=
    match cursor with
    | .inBody _ cleanup => .ok (.inr (.inCleanup current cleanup)) reached
    | .inCleanup pending _ =>
      match adjudicate pending current with
      | .ok result => .ok (.inl result) reached
      | .error error => .error (.defined error) reached
    | .inRecover _ handler otherwise =>
      match current with
      | .ok none => .ok (.inr (.inElse otherwise)) reached
      | .ok (some value) => .ok (.inl (some value)) reached
      | .error error => .ok (.inr (.inHandler error handler)) reached
    | .inHandler _ _ | .inElse _ =>
      match current with
      | .ok result => .ok (.inl result) reached
      | .error error => .error (.defined error) reached
    | _ => .error .unsupportedExceptionContext reached

def route (cursor : Cursor layout operand) (reached : environment) (current : Completion) :
    EStateM.Result Failure environment (Progress layout operand) :=
  routeExit cursor reached (.complete current)

def onFailure (cursor : Cursor layout operand) (reached : environment) :
    Failure → EStateM.Result Failure environment (Progress layout operand)
  | .defined error => route cursor reached (.error error)
  | fault => .error fault reached

def iterationItems? (heap : Heap) (freshList : Bool) (value : Value) : Option (List Value) := do
  if freshList then
    let .flatList object := value | none
    let items ← heap.flatListContents? object
    if items.length ≤ 8 then some (items.map Value.ofTupleElement) else none
  else match value with
    | .text text => if text.points.length ≤ 128 then some (text.singletons.map .text) else none
    | _ => do
      let items ← heap.flatTupleContents? value
      if items.length ≤ 8 then some (items.map Value.ofTupleElement) else none

/-- Evaluate each element once, left to right. The saved values retain their
object identities; no tuple descriptor escapes a private RHS display. -/
def evalParallel (ops : Operations layout environment operand read) :
    List operand → EStateM Failure environment (List Value)
  | [] => fun before => .ok [] before
  | source :: rest => fun before =>
    match ops.eval before source with
    | .error failure reached => .error failure reached
    | .ok value reached =>
      match evalParallel ops rest reached with
      | .error failure reached => .error failure reached
      | .ok values reached => .ok (value :: values) reached

/-- Visit the already matched targets from left to right, including repeated
names. In the event of a model fault, keep the preceding reached writes. -/
def writeParallel (ops : Operations layout environment operand read)
    (writeGlobal : environment → String → Value → environment) :
    List (Destination layout × Value) → EStateM Failure environment Unit
  | [] => pure ()
  | (destination, value) :: rest => fun before =>
    let write := match destination with
      | .slot slot => ops.write before slot value
      | .global name => .ok (writeGlobal before name value)
    match write with
    | .ok reached => writeParallel ops writeGlobal rest reached
    | .error fault => .error fault before

def matchBreakFilter (value : Value) (actual : ExceptionClass) : Except Failure Bool :=
  match value.exceptionTargets? with
  | some classes => .ok (classes.any fun expected => decide (expected.catches actual))
  | none => (Try.checkedClass value).map fun expected => decide (expected.catches actual)

/-- Resolve and validate the handler only for a delivered error from the protected
store. A non-match propagates that same error; a failed filter replaces it. -/
def breakOnFailure (ops : Operations layout environment operand read) (cursor : Cursor layout operand)
    (filter : operand) (reached : environment) : Failure → EStateM.Result Failure environment (Progress layout operand)
  | .defined pending =>
    match ops.eval reached filter with
    | .error failure after => onFailure cursor after failure
    | .ok value after =>
      match matchBreakFilter value pending.classify with
      | .error failure => onFailure cursor after failure
      | .ok true => routeExit cursor after .break_
      | .ok false => onFailure cursor after (.defined pending)
  | failure => .error failure reached

def advanceSuite (ops : Operations layout environment operand read)
    (writeGlobal : environment → String → Value → environment) (before : environment)
    (cursor : Cursor layout operand) : EStateM.Result Failure environment (Progress layout operand) :=
  match cursor.actions with
  | [] => route cursor before (.ok none)
  | .action action :: rest =>
    match Try.step ops cursor.active? before action with
    | .ok _ reached => .ok (.inr (cursor.resume rest)) reached
    | .error failure reached => onFailure cursor reached failure
  | .storeGlobal name source :: rest =>
    match ops.eval before source with
    | .ok value reached => .ok (.inr (cursor.resume rest)) (writeGlobal reached name value)
    | .error failure reached => onFailure cursor reached failure
  | .ret source :: _ =>
    match ops.eval before source with
    | .ok value reached => route cursor reached (.ok (some value))
    | .error failure reached => onFailure cursor reached failure
  | .parallel destinations values :: rest =>
    match evalParallel ops values before with
    | .error failure reached => onFailure cursor reached failure
    | .ok values reached =>
      match checkUnpackArity destinations.length values.length with
      | .error failure => onFailure cursor reached failure
      | .ok () =>
        match writeParallel ops writeGlobal (destinations.zip values) reached with
        | .error failure reached => onFailure cursor reached failure
        | .ok () reached => .ok (.inr (cursor.resume rest)) reached
  | .branch test yes no :: rest =>
    match ops.eval before test with
    | .ok (.bool selected) reached => .ok (.inr (cursor.resume ((if selected then yes else no) ++ rest))) reached
    | .ok _ reached => .error .unsupportedPreparedCall reached
    | .error failure reached => onFailure cursor reached failure
  | .each destination source freshList body otherwise :: rest =>
    match ops.eval before source with
    | .ok value reached =>
      match iterationItems? (ops.heap reached) freshList value with
      | some items => .ok (.inr (.forNext destination (.snapshot items) body otherwise (cursor.resume rest))) reached
      | none =>
        if freshList then .error .unsupportedPreparedCall reached else
          match ops.acquireIteration reached value with
          | .ok iterator after => .ok (.inr (.forNext destination (.live iterator) body otherwise (cursor.resume rest))) after
          | .error failure after => onFailure cursor after failure
    | .error failure reached => onFailure cursor reached failure
  | .while_ test body otherwise :: rest =>
    .ok (.inr (.whileTest test body otherwise (cursor.resume rest))) before
  | .breakOn destination input filter :: rest =>
    match Try.step ops cursor.active? before (.store destination input) with
    | .ok () reached => .ok (.inr (cursor.resume rest)) reached
    | .error failure reached => breakOnFailure ops cursor filter reached failure
  | .protect body cleanup :: rest => .ok (.inr (.protectedBody body cleanup (cursor.resume rest))) before
  | .break_ :: _ => routeExit cursor before .break_
  | .continue_ :: _ => routeExit cursor before .continue_

/-- One action, iterator advance or unwind transition. A fuel cutoff retains
its pending state; it has not delivered a return or exception. -/
def advance (ops : Operations layout environment operand read)
    (writeGlobal : environment → String → Value → environment) (before : environment) :
    Cursor layout operand → EStateM.Result Failure environment (Progress layout operand)
  | .forNext _ (.snapshot []) _ otherwise outer => .ok (.inr (outer.resume (otherwise ++ outer.actions))) before
  | .forNext destination (.snapshot (item :: remaining)) body otherwise outer =>
    match ops.write before destination item with
    | .ok reached => .ok (.inr (.forBody destination (.snapshot remaining) body otherwise body outer)) reached
    | .error failure => onFailure outer before failure
  | .forNext destination (.live iterator) body otherwise outer =>
    match ops.nextIteration before iterator with
    | .ok (some item) reached =>
      match ops.write reached destination item with
      | .ok after => .ok (.inr (.forBody destination (.live iterator) body otherwise body outer)) after
      | .error failure => onFailure outer reached failure
    | .ok none reached => .ok (.inr (outer.resume (otherwise ++ outer.actions))) reached
    | .error failure reached => onFailure outer reached failure
  | .unwind pending outer => routeExit outer before pending
  | .whileTest test body otherwise outer =>
    match ops.eval before test with
    | .ok value reached =>
      if value.truth (ops.heap reached) then .ok (.inr (.whileBody test body otherwise body outer)) reached
      else .ok (.inr (outer.resume (otherwise ++ outer.actions))) reached
    | .error failure reached => onFailure outer reached failure
  | cursor => advanceSuite ops writeGlobal before cursor

end Silmaril.Languages.Python.Core.Closure.Try.Finally
