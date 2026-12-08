module

public import Init.Data.Array.Lemmas

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.CallDepth

/-- Linked code identity, not the identity of a closure or of a call site. -/
inductive Code where
  | module (id : Nat)
  | function (id : Nat)
  deriving DecidableEq, Repr

/-- `user` includes the module initializer. Recursion permission belongs to
this callee's code. Host callbacks enter a `builtin` before calling back. -/
inductive Frame where
  | user (code : Code) (allowRecursion : Bool)
  | builtin
  deriving DecidableEq, Repr

abbrev Stack := Array Frame

/-- The Go check includes the frame whose entry is being attempted. -/
def maxDepth : Nat := 100000

inductive Fault where
  | overflow (attemptedDepth : Nat)
  | reentry (code : Code)
  deriving DecidableEq, Repr

/-- Diagnostic of the accounting protocol only. This is not a projection of
`Lists.Error.recursiveActivationLimit` or an evaluator-fuel fault. -/
def overflowBytes? : Fault → Option ByteArray
  | .overflow _ => some "Starlark stack overflow".toUTF8
  | .reentry _ => none

def hasCode (code : Code) : Frame → Bool
  | .user other _ => decide (other = code)
  | .builtin => false

/-- Called only after dispatch has found a callable and expanded the actuals.
Go pushes first and checks before binding arguments; on rejection that push
is unwound. Report its depth without retaining the rejected frame. A builtin
pushes unconditionally, including at the boundary. -/
def enter (frame : Frame) (stack : Stack) : EStateM.Result Fault Stack Unit :=
  match frame with
  | .builtin => .ok () (stack.push frame)
  | .user _ true =>
      if stack.size + 1 > maxDepth then .error (.overflow (stack.size + 1)) stack
      else .ok () (stack.push frame)
  | .user code false =>
      if stack.any (hasCode code) then .error (.reentry code) stack
      else .ok () (stack.push frame)

/-- A continuation retires the most recent admitted frame on return or fault.
`none` at the root signals an unmatched exit rather than underflowing. -/
def leave (stack : Stack) : Option (Frame × Stack) :=
  stack.back?.map fun frame => (frame, stack.pop)

/-- Expose the admitted stack to a single binding step without executing a
callee body on the Lean stack. Successful binding leaves the callee active
for a continuation. Binding faults pop that frame but keep the payload left
by binding. Rejected entries never call the binder. -/
def beginCall {ε σ α : Type} (frame : Frame) (bindArgs : Stack → EStateM ε σ α) :
    EStateM (Sum Fault ε) (Stack × σ) α := fun (caller, before) =>
  match enter frame caller with
  | .error fault reached => .error (.inl fault) (reached, before)
  | .ok () active =>
    match bindArgs active before with
    | .ok bound after => .ok bound (active, after)
    | .error fault after => .error (.inr fault) (active.pop, after)

end Silmaril.Languages.Starlark.Functions.CallDepth
