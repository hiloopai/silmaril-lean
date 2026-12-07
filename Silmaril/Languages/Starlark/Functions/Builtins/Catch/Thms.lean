module

public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Catch

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Catch

open Lists
open Lists.Iteration (finishState restoreIterators)

/-- Only a typed bounds fault supplies the original signed operand and the
byte count. The empty case never computes a negative upper bound. -/
theorem errorBytes_bytesIndexRange (i : Int) (length : Nat) :
    errorBytes? (.bytesIndexRange i length) = some (match length with
      | 0 => s!"index {i} out of range: empty bytes".toUTF8.data
      | last + 1 => s!"bytes index {i} out of range [{-(Int.ofNat (last + 1))}:{last}]".toUTF8.data) := by
  cases length <;> rfl

/-- Shared index faults do not reveal the receiver kind. -/
theorem errorBytes_indexRange (i : Int) (length : Nat) : errorBytes? (.indexRange i length) = none := rfl

/-- Only the exact bytes/text addition tag contributes these diagnostics. -/
theorem errorBytes_bytesTextAdd (order : BytesTextOrder) :
    errorBytes? (.bytesTextAdd order) = some (match order with
      | .bytesLeft => "unknown binary op: bytes + string".toUTF8.data
      | .bytesRight => "unknown binary op: string + bytes".toUTF8.data) := by
  cases order <;> rfl

/-- A scalar operand-type fault does not establish either operand's kind. -/
theorem errorBytes_binaryType (op : BinaryOp) : errorBytes? (.scalarOperation (.binaryType op)) = none := rfl

theorem finishes_iff (input out : Outcome Lists.Value) : Finishes input out ↔ finish input = out :=
  Proofs.Languages.Starlark.Functions.Builtins.Catch.finishes_iff input out

theorem run_eq_of_runs {calls : Lists.Value → State → Outcome Lists.Value → Prop}
    {callback : Lists.Value → Meaning Lists.Value}
    (sound : ∀ fn state out, calls fn state out → callback fn state = out)
    {actual : Actual} {state : State} {out : Outcome Lists.Value} (h : Runs calls actual state out) :
    run callback actual state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.Catch.run_eq_of_runs sound h

theorem runs_of_run {calls : Lists.Value → State → Outcome Lists.Value → Prop}
    {callback : Lists.Value → Meaning Lists.Value}
    (complete : ∀ fn state, calls fn state (callback fn state)) (actual : Actual) (state : State) :
    Runs calls actual state (run callback actual state) :=
  Proofs.Languages.Starlark.Functions.Builtins.Catch.runs_of_run complete actual state

/-- Delivering a value or propagating a fault never changes the reached state. -/
theorem finish_retains (input : Outcome Lists.Value) : finishState (finish input) = finishState input :=
  Proofs.Languages.Starlark.Functions.Builtins.Catch.finish_retains input

/-- Callback effects survive every disposition; the catch boundary restores
exactly the prior iterator stack, including duplicated enclosing guards. -/
theorem run_retains (callback : Lists.Value → Meaning Lists.Value) (actual : Actual) (state : State)
    {fn : Lists.Value} (ready : unpack actual = .ok fn) :
    finishState (run callback actual state) =
      { finishState (callback fn state) with iterators := state.iterators } := by
  simp only [run, ready, finish_retains]
  cases callback fn state <;> rfl

end Silmaril.Languages.Starlark.Functions.Builtins.Catch
