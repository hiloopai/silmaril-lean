module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ExceptionalTry.Defs

/-! A named module truth test with a single checked raise arm. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TruthRaise

open Source (Stmt Name Scope)
open Core.Closure (Heap Value Failure)

structure Plan (scope : Scope) where
  subject : Name
  reference : GlobalReference scope subject
  arm : ExceptionalTry.RaiseCall scope

inductive Translation (scope : Scope) : Stmt → Plan scope → Prop where
  | checked {name reference source call} (arm : ExceptionalTry.RaiseCall.Translation scope source call) :
      Translation scope (.if_ (.unary .not_ (.name name)) [source] []) ⟨name, reference, call⟩

def check? (scope : Scope) : (source : Stmt) → Option {plan // Translation scope source plan}
  | .if_ (.unary .not_ (.name name)) [arm] [] => do
    let reference ← globalReference? scope name
    let checked ← ExceptionalTry.raiseCall? scope arm
    return ⟨⟨name, reference, checked.val⟩, .checked checked.property⟩
  | _ => none

/-- Only values with an exact truth test, not instance or metaclass hooks.
A plain live class object uses stock `type` truth, not its instances' methods.
The module lookup bridge can use `.none` for a present opaque value, so
this profile deliberately does not decide truth for `.none`. -/
def truth? (heap : Heap) : Value → Option Bool
  | .function _ => some true
  | .linkedClass cls =>
    (heap.liveClassDefinition cls).bind fun live => if live.metaclass.isNone then some true else none
  | .bool value => some value
  | value@(.int _) | value@(.text _) | value@(.bytes _) | value@(.float64 _) => some (value.truth heap)
  | _ => none

def raiseCallee? : Value → Option ExceptionalTry.RaiseValue
  | .exceptionClass kind => some (.stockClass kind)
  | .exceptionInstance value => some (.exceptionInstance value)
  | .bool _ | .int _ | .text _ | .bytes _ | .float64 _ => some .nonCallable
  | _ => none

/-- Use the checked raise payload settlement. Save the selected constructor
before reading its argument; do not classify it until after that read. -/
def raiseArm {scope : Scope} (read : Name → Except Failure Value) (arm : ExceptionalTry.RaiseCall scope) :
    Except Failure Unit := do
  let callee ← read arm.name
  let actuals ← match arm.argument with
    | none => pure ExceptionalTry.RaiseArguments.empty
    | some (.text text) => pure (.one (some text))
    | some (.read name _) => do
      let value ← read name
      pure (.one (match value with | .text text => some text | _ => none))
  let some error := (raiseCallee? callee).bind (·.construct actuals) | throw .unsupportedPreparedCall
  throw (.defined error)

/-- Read the guard exactly once, and do not evaluate the raise operands
on a successful truth test. This path does not enter a linked frame. -/
def run {scope : Scope} (heap : Heap) (read : Name → Except Failure Value) (plan : Plan scope) :
    Except Failure Unit := do
  let value ← read plan.subject
  let some truth := truth? heap value | throw .unsupportedPreparedCall
  if truth then pure () else raiseArm read plan.arm

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TruthRaise
