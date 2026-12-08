module

public import Silmaril.Languages.Starlark.Functions.Denotation.Defs
public import Silmaril.Languages.Starlark.Functions.CallDepth.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Continuation

open Lists
open Lists.Iteration (Flow)
open Lowering (callValue)

/-- Only `.done` is a language outcome. The independent call-depth fault and
unsupported paths are never forged as language errors or evaluator fuel. -/
inductive Progress (α : Type) where
  | done (out : α)
  | unsupported (state : State)
  | entryFault (fault : CallDepth.Fault) (state : State)

/-- This entry point is a single top-level initializer, with no host catalog. -/
def rootStack : CallDepth.Stack := #[.user (.module 0) false]

/-- No call, loops, defaults, or hidden frame changes in this leaf executor.
An unsupported callee body is detected *after* ordinary entry and binding. -/
def isLeaf : Body → Bool
  | .returnExpr (.atom _) => true
  | .seq (.assignExpr _ (.atom _)) (.returnExpr (.atom _)) => true
  | _ => false

/-- The suspended assignment and both live frames. The successful `beginCall`
has not yet entered the body or written the assignment destination. -/
structure Suspended where
  destination : Binding
  caller : State
  stack : CallDepth.Stack
  body : Body
  active : State

/-- Binding and packing are the same operations as the ordinary evaluator.
Allocate frame slots only after binding and packing succeed. -/
def bindFrame (declaration : Declaration) (closure : Closure) (actual : Actual) : Meaning Unit := do
  let bound ← fromExcept (declaration.bind closure.defaults actual)
  let assigned ← packArgs declaration.signature bound
  fun reached => .ok () (activate reached declaration closure.captures assigned)

/-- After operand evaluation and lookup, use the call-depth boundary for the
actual linked user entry. This profile uses unmarked code, as in the oracle. -/
def suspendAt (program : Program) (stack : CallDepth.Stack) (destination : Binding) (caller : State)
    (callee : Lists.Value) (actual : Actual) : Progress (Except (Error × State) Suspended) :=
  match callee with
  | .builtin _ => .unsupported caller
  | .function address =>
    match getClosure address caller with
    | .error fault reached => .done (.error (fault, reached))
    | .ok closure reached =>
      match program[closure.declaration]? with
      | none => .done (.error (.unknownDeclaration closure.declaration, reached))
      | some declaration =>
        match CallDepth.beginCall (.user (.function closure.declaration) false)
            (fun _ => bindFrame declaration closure actual) (stack, reached) with
        | .error (.inl fault) (_, after) => .entryFault fault after
        | .error (.inr fault) (_, after) => .done (.error (fault, after))
        | .ok () (stack, active) => .done (.ok ⟨destination, caller, stack, declaration.body, active⟩)
  | _ => .done (.error (.notCallable, caller))

def suspend (program : Program) (destination : Binding) (caller : State) (callee : Lists.Value)
    (actual : Actual) : Progress (Except (Error × State) Suspended) :=
  suspendAt program rootStack destination caller callee actual

/-- Resume with the caller's bindings, keeping the reached heap. A fault from
inside the user body never writes the suspended assignment destination. -/
def resume (call : Suspended) (out : Outcome Flow) : Progress (Outcome Flow) :=
  match CallDepth.leave call.stack with
  | some (_, callerStack) =>
    if callerStack == rootStack then
      .done (match out with
        | .ok flow reached => .ok .next ((restoreCaller call.caller reached).write call.destination (callValue flow))
        | .error fault reached => .error fault (restoreCaller call.caller reached))
    else .unsupported (restoreCaller call.caller (match out with | .ok _ s | .error _ s => s))
  | none => .unsupported (restoreCaller call.caller (match out with | .ok _ s | .error _ s => s))

/-- A leaf body delegates to existing atomic semantics and cannot run another
call. This driver never recursively invokes itself from an activation. -/
def runSuspended (program : Program) (call : Suspended) : Progress (Outcome Flow) :=
  if isLeaf call.body then resume call (denoteBody program [] call.body call.active)
  else .unsupported (restoreCaller call.caller call.active)

def dispatch (program : Program) (destination : Binding) (callee : Lists.Value) (actual : Actual)
    (state : State) : Progress (Outcome Flow) :=
  match suspend program destination state callee actual with
  | .done (.error (fault, reached)) => .done (.error fault reached)
  | .done (.ok call) => runSuspended program call
  | .unsupported reached => .unsupported reached
  | .entryFault fault reached => .entryFault fault reached

/-- At most one atomic positional operand. There are no spreads or keywords in
this slice. The same expansion operation is still used before dispatch. -/
def operands (callee : Lists.Expr) (arg : Option Lists.Expr) : Meaning (Lists.Value × Actual) := do
  let fn ← Lists.denote callee
  let positional ← arg.toList.mapM Lists.denote
  let actual ← (EvaluatedArguments.mk positional [] none none).expand
  pure (fn, actual)

def assignCall (program : Program) (destination : Binding) (callee : Lists.Expr)
    (arg : Option Lists.Expr) (state : State) : Progress (Outcome Flow) :=
  match operands callee arg state with
  | .error fault reached => .done (.error fault reached)
  | .ok (fn, actual) reached => dispatch program destination fn actual reached

/-- Execute exactly the admitted root syntax. The ordinary permission-based
evaluator is used only for root forms known not to contain a call. -/
def runBody (program : Program) (body : Body) (state : State) : Progress (Outcome Flow) :=
  match body with
  | .assignExpr target (.call (.atom callee) [] [] none none) => assignCall program target callee none state
  | .assignExpr target (.call (.atom callee) [.atom arg] [] none none) => assignCall program target callee (some arg) state
  | .assignExpr _ (.atom _) => .done (denoteBody program (List.range program.size) body state)
  | .define _ id =>
    if (defaultOperands program id).isEmpty then .done (denoteBody program (List.range program.size) body state)
    else .unsupported state
  | _ => .unsupported state

end Silmaril.Languages.Starlark.Functions.Continuation
