module

public import Silmaril.Languages.Python.Core.Text.Defs

/-! # Checked generator-function frames

The program and frame do not contain host continuations or executor values.
The frame retains source slots and, in a range loop, the reached cursor
address, the loop body, and the suffix after the last executed instruction.
Only the runner's transient requests use a continuation.
-/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.Generator

inductive Local where
  | none
  | int (value : Int)
  | list (address : Nat)
  | text (value : Core.Text)
  deriving DecidableEq, Repr

inductive Read where
  | local (slot : Nat)
  | literal (value : Local)
  deriving DecidableEq, Repr

inductive Step where
  | assign (slot : Nat) (rhs : Read)
  | emptyList (slot : Nat)
  | append (receiver : Nat) (argument : Read)
  | add (slot : Nat) (rhs : Read)
  | yieldValue (value : Read)
  | yieldAssign (target : Nat) (value : Read)
  | assertEqual (name : String) (left right : Read)
  /-- Only a checked positional arity rejection is implemented. -/
  | callAssign (target : Nat) (name : String) (arguments : List Read)
  deriving DecidableEq, Repr

inductive Clause where
  | step (instruction : Step)
  | eachRange (target : Nat) (arguments : List Read) (body : List Step)
  | whileLess (left right : Read) (body : List Step)
  /-- Internal continuation: finish these steps before retesting the guard. -/
  | whileSuffix (left right : Read) (body pending : List Step)
  deriving DecidableEq, Repr

structure Definition where
  name : String
  localCount : Nat
  positionalSlots : List Nat
  code : List Clause
  deriving DecidableEq, Repr

structure Loop where
  target : Nat
  iterator : Nat
  body : List Step
  /-- `none` means the next operation is a pull. Otherwise execute the
  retained suffix before pulling again, even when the suffix is empty. -/
  pending : Option (List Step) := none
  deriving DecidableEq, Repr

structure Frame where
  locals : List (Option Local)
  pending : List Clause
  loop : Option Loop := none
  /-- The destination of the suspended yield expression, not yet assigned. -/
  resumeSlot : Option Nat := none
  deriving DecidableEq, Repr

inductive Fault where
  | unbound (slot : Nat)
  | badSlot
  | operand
  | reply
  | fuel
  deriving DecidableEq, Repr

def Frame.readSlot (frame : Frame) (slot : Nat) : Except Fault Local :=
  match frame.locals[slot]? with
  | none => .error .badSlot
  | some none => .error (.unbound slot)
  | some (some value) => .ok value

def Frame.read (frame : Frame) : Read → Except Fault Local
  | .local slot => frame.readSlot slot
  | .literal value => .ok value

def Frame.write (frame : Frame) (slot : Nat) (value : Local) : Except Fault Frame :=
  if slot < frame.locals.length then .ok { frame with locals := frame.locals.set slot (some value) }
  else .error .badSlot

/-- The checked `next` protocol supplies `None`. Clear the destination before
running the retained suffix, so another resume cannot replay the store. -/
def Frame.resumeNext (frame : Frame) : Except Fault Frame :=
  match frame.resumeSlot with
  | none => .ok frame
  | some slot => ({ frame with resumeSlot := none }).write slot .none

/-- At call time only the supplied positional slots are filled. No body
request (including an iterator acquisition) runs during binding. -/
def Definition.bind (definition : Definition) (arguments : List Local) : Except Fault Frame := do
  let fresh : Frame := ⟨List.replicate definition.localCount none, definition.code, none, none⟩
  (definition.positionalSlots.zip arguments).foldlM (fun frame (slot, value) => frame.write slot value) fresh

inductive Request where
  | emptyList
  | append (address : Nat) (argument : Local)
  | acquireRange (arguments : List Read) (frame : Frame)
  | pull (iterator : Nat)
  | assertEqual (name : String) (left right : Read) (frame : Frame)
  | rejectCall (name : String) (arguments : List Read) (frame : Frame)
  deriving DecidableEq, Repr

inductive Reply where
  | value (value : Local)
  | cursor (address : Nat)
  | unit
  | exhausted
  deriving DecidableEq, Repr

inductive Decision where
  | complete
  | proceed (frame : Frame)
  | yielded (value : Local) (frame : Frame)
  | request (request : Request) (next : Reply → Except Fault Frame)

/-- `continuation` already points past the reached instruction. It is
committed on yield, so resumption never issues that instruction again. -/
def decideStep (frame continuation : Frame) : Step → Except Fault Decision
  | .assign slot rhs => do return .proceed (← continuation.write slot (← frame.read rhs))
  | .emptyList slot => return .request .emptyList fun
      | .value value => continuation.write slot value
      | _ => .error .reply
  | .append receiver arg => do
    let .list address ← frame.readSlot receiver | throw .operand
    let value ← frame.read arg
    return .request (.append address value) fun
      | .unit => .ok continuation
      | _ => .error .reply
  | .add slot rhs => do
    let .int old ← frame.readSlot slot | throw .operand
    let .int delta ← frame.read rhs | throw .operand
    return .proceed (← continuation.write slot (.int (old + delta)))
  | .yieldValue value => do return .yielded (← frame.read value) continuation
  | .yieldAssign target value => do
    return .yielded (← frame.read value) { continuation with resumeSlot := some target }
  | .assertEqual name left right => return .request (.assertEqual name left right frame) fun
      | .unit => .ok continuation
      | _ => .error .reply
  | .callAssign _ name arguments =>
    return .request (.rejectCall name arguments frame) (fun _ => .error .reply)

def decide (frame : Frame) : Except Fault Decision :=
  match frame.loop with
  | some active =>
    match active.pending with
    | some (first :: rest) => decideStep frame { frame with loop := some { active with pending := some rest } } first
    | some [] => .ok (.proceed { frame with loop := some { active with pending := none } })
    | none => .ok (.request (.pull active.iterator) fun
      | .value value => ({ frame with loop := some { active with pending := some active.body } }).write active.target value
      | .exhausted => .ok { frame with loop := none }
      | _ => .error .reply)
  | none =>
    match frame.pending with
    | [] => .ok .complete
    | .step first :: rest => decideStep frame { frame with pending := rest } first
    | .eachRange target arguments body :: rest => .ok (.request (.acquireRange arguments frame) fun
      | .cursor iterator => .ok { frame with pending := rest, loop := some ⟨target, iterator, body, none⟩ }
      | _ => .error .reply)
    | .whileLess left right body :: rest => do
      let l ← frame.read left
      let r ← frame.read right
      let (.int i, .int j) := (l, r) | throw .operand
      let pending := if i < j then .whileSuffix left right body body :: rest else rest
      return .proceed { frame with pending }
    | .whileSuffix left right body (first :: suffix) :: rest =>
      decideStep frame { frame with pending := .whileSuffix left right body suffix :: rest } first
    | .whileSuffix left right body [] :: rest =>
      .ok (.proceed { frame with pending := .whileLess left right body :: rest })

inductive Outcome (Error : Type) where
  | yielded (value : Local) (frame : Frame)
  | complete
  | failed (error : Error)
  | refused (fault : Fault)
  deriving Repr

def projectReply {H K Error : Type} (project : H → K) :
    EStateM.Result Error H Reply → EStateM.Result Error K Reply
  | .ok value reached => .ok value (project reached)
  | .error error reached => .error error (project reached)

/-- Issue only the reached request; commit its effects before deciding the
next instruction. There is no speculative traversal past a yield or fault. -/
def run {H Error : Type} (perform : H → Request → EStateM.Result Error H Reply) :
    Nat → Frame → H → Outcome Error × H
  | 0, _, heap => (.refused .fuel, heap)
  | fuel + 1, frame, heap =>
    match decide frame with
    | .error fault => (.refused fault, heap)
    | .ok .complete => (.complete, heap)
    | .ok (.yielded value next) => (.yielded value next, heap)
    | .ok (.proceed next) => run perform fuel next heap
    | .ok (.request request next) =>
      match perform heap request with
      | .error error reached => (.failed error, reached)
      | .ok response reached =>
        match next response with
        | .error fault => (.refused fault, reached)
        | .ok continuation => run perform fuel continuation reached

end Silmaril.Languages.Python.Core.Closure.Generator
