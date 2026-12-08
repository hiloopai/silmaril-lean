module

public import Silmaril.Languages.Starlark.Functions.Continuation.Nested.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Continuation.Nested
import Silmaril.Languages.Starlark.Functions.CallDepth.Thms

public section

namespace Silmaril.Languages.Starlark.Functions.Continuation.Nested

open Lists
open Lists.Iteration (Flow)

/-- The domain is the reached `.done` outcomes within `budget` requests per
root command, with unmarked linked entry. Agreement includes faults and the
whole residual state. Stops are deliberately outside the claim. -/
theorem runBody_sound (program : Program) (budget : Nat) (body : Body) (state : State) (out : Outcome Flow)
    (ran : runBody program budget body state = .done out) : Functions.run program body state = out :=
  Proofs.Languages.Starlark.Functions.Continuation.Nested.runBody_sound program budget body state out ran

/-- A fault does not write the suspended target or evaluate its tail. -/
theorem deliver_fault (pending : Pending) (fault : Error) (state : State) :
    deliver pending (.error fault state) = .error fault (restoreCaller pending.caller state) := by
  cases pending with
  | mk caller target tail => cases tail <;> rfl

/-- Each unwind step retires exactly the admitted frame. The state passed to
remaining callers has the same heap as at the fault. -/
theorem unwind_fault (pending : Pending) (rest : List Pending) (stack : CallDepth.Stack)
    (frame : CallDepth.Frame) (fault : Error) (state : State) :
    unwind (pending :: rest) (stack.push frame) (.done (.error fault state)) =
      unwind rest stack (.done (.error fault (restoreCaller pending.caller state))) := by
  simp only [unwind, CallDepth.leave_push, deliver_fault]

end Silmaril.Languages.Starlark.Functions.Continuation.Nested
