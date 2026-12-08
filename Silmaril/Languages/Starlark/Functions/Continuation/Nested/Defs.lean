module

public import Silmaril.Languages.Starlark.Functions.Continuation.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Continuation.Nested

open Lists
open Lists.Iteration (Flow)

/-- These stops are not language outcomes. In particular, exhausting the
explicit request budget is not a rejected Starlark frame. -/
inductive Stop where
  | unsupported
  | exhausted
  | entry (fault : CallDepth.Fault)
  deriving Repr

inductive Result (α : Type) where
  | done (out : α)
  | stopped (reason : Stop) (reached : State)

structure Request where
  target : Binding
  callee : Lists.Expr
  arg : Option Lists.Expr

/-- The exact expression represented by a supported call request. -/
def Request.body (request : Request) : Body :=
  .assignExpr request.target (.call (.atom request.callee) (request.arg.toList.map Lowering.Expr.atom) [] none none)

def request? : Body → Option Request
  | .assignExpr target (.call (.atom callee) [] [] none none) => some ⟨target, callee, none⟩
  | .assignExpr target (.call (.atom callee) [.atom arg] [] none none) => some ⟨target, callee, some arg⟩
  | _ => none

/-- The root has no return expression; a suspended user body has one atom
left to evaluate after the assignment. -/
structure Pending where
  caller : State
  target : Binding
  tail : Option Lists.Expr

def afterAssignment (tail : Option Lists.Expr) (out : Outcome Flow) : Outcome Flow :=
  match tail with
  | none => out
  | some atom => Outcome.resume out fun _ state =>
      Outcome.resume (Lists.denote atom state) fun value reached => .ok (.returned value) reached

def deliver (pending : Pending) (out : Outcome Flow) : Outcome Flow :=
  afterAssignment pending.tail (match out with
    | .ok flow reached => .ok .next ((restoreCaller pending.caller reached).write pending.target (Lowering.callValue flow))
    | .error fault reached => .error fault (restoreCaller pending.caller reached))

/-- LIFO retirement. Stops and language faults restore every caller without
writing a pending destination or evaluating its return expression. -/
def unwind : List Pending → CallDepth.Stack → Result (Outcome Flow) → Result (Outcome Flow)
  | [], _, out => out
  | pending :: rest, stack, out =>
    match CallDepth.leave stack with
    | none => .stopped .unsupported (restoreCaller pending.caller (match out with
        | .done (.ok _ state) | .done (.error _ state) | .stopped _ state => state))
    | some (_, parent) =>
      unwind rest parent (match out with
        | .done reached => .done (deliver pending reached)
        | .stopped reason reached => .stopped reason (restoreCaller pending.caller reached))

/-- One budget unit per request (including the initial module assignment).
Operands are not started if no unit remains. The only recursive calls here
are tail transitions with an explicit pending stack, not evaluator calls. -/
def drive (program : Program) : Nat → List Pending → CallDepth.Stack → Request →
    Option Lists.Expr → State → Result (Outcome Flow)
  | 0, pending, stack, _, _, state => unwind pending stack (.stopped .exhausted state)
  | remaining + 1, pending, stack, request, tail, state =>
    match operands request.callee request.arg state with
    | .error fault reached => unwind pending stack (.done (.error fault reached))
    | .ok (fn, actual) reached =>
      match suspendAt program stack request.target reached fn actual with
      | .unsupported after => unwind pending stack (.stopped .unsupported after)
      | .entryFault fault after => unwind pending stack (.stopped (.entry fault) after)
      | .done (.error (fault, after)) => unwind pending stack (.done (.error fault after))
      | .done (.ok call) =>
        let pushed := ⟨call.caller, call.destination, tail⟩ :: pending
        if isLeaf call.body then
          unwind pushed call.stack (.done (denoteBody program [] call.body call.active))
        else
          match call.body with
          | .seq first (.returnExpr (.atom atom)) =>
            match request? first with
            | some inner => drive program remaining pushed call.stack inner (some atom) call.active
            | none => unwind pushed call.stack (.stopped .unsupported call.active)
          | _ => unwind pushed call.stack (.stopped .unsupported call.active)

/-- Root non-call forms use the predecessor's call-free path only. -/
def runBody (program : Program) (budget : Nat) (body : Body) (state : State) : Result (Outcome Flow) :=
  match request? body with
  | some request => drive program budget [] rootStack request none state
  | none =>
    match body with
    | .assignExpr _ (.atom _) | .define _ _ =>
      match Continuation.runBody program body state with
      | .done out => .done out
      | .unsupported reached => .stopped .unsupported reached
      | .entryFault fault reached => .stopped (.entry fault) reached
    | _ => .stopped .unsupported state

end Silmaril.Languages.Starlark.Functions.Continuation.Nested
