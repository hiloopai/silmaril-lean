module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ListSlice.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ExceptionalTry.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! # Live list identity guarding one checked module raise -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ListIdentity

open Source (Expr Scope Stmt)
open Core.Closure (Failure Frame Heap Value)
open Core.Closure.Executor (GlobalLookup Preparation readListSliceOperand withHeap)
open Core.Closure.ListSlice (Input contents)

structure Test where
  left : Input
  right : Input
  different : Bool

inductive TestTranslation (scope : Scope) : Expr → Test → Prop where
  | identity {left right lhs rhs operator different}
      (first : ListSlice.Operand scope left lhs) (second : ListSlice.Operand scope right rhs)
      (checked : identityOperator? operator = some (if different then .isNot else .is_)) :
      TestTranslation scope (.comparison left [(operator, right)]) ⟨lhs, rhs, different⟩
  | negate {source test} (inner : TestTranslation scope source test) :
      TestTranslation scope (.unary .not_ source) { test with different := !test.different }

def comparison? (scope : Scope) : (source : Expr) → Option {test // TestTranslation scope source test}
  | .comparison left [(operator, right)] => do
    let lhs ← ListSlice.operand? scope left
    let rhs ← ListSlice.operand? scope right
    match checked : identityOperator? operator with
    | some .is_ => some ⟨⟨lhs.val, rhs.val, false⟩, .identity lhs.property rhs.property checked⟩
    | some .isNot => some ⟨⟨lhs.val, rhs.val, true⟩, .identity lhs.property rhs.property checked⟩
    | none => none
  | _ => none

def test? (scope : Scope) : (source : Expr) → Option {test // TestTranslation scope source test}
  | .unary .not_ source => do
    let inner ← comparison? scope source
    return ⟨{ inner.val with different := !inner.val.different }, .negate inner.property⟩
  | source => comparison? scope source

structure Guard (scope : Scope) where
  condition : Test
  branch : ExceptionalTry.RaiseCall scope

inductive Translation (scope : Scope) : Stmt → Guard scope → Prop where
  | guarded {source statement test branch}
      (condition : TestTranslation scope source test) (raised : ExceptionalTry.RaiseCall.Translation scope statement branch) :
      Translation scope (.if_ source [statement] []) ⟨test, branch⟩

/-- No else-suite, arbitrary call, or comparison other than exact identity.
A branch is checked but not evaluated while deciding the test. -/
def check? (scope : Scope) : (statement : Stmt) → Option {guard // Translation scope statement guard}
  | .if_ source [statement] [] => do
    let condition ← test? scope source
    let branch ← ExceptionalTry.raiseCall? scope statement
    return ⟨⟨condition.val, branch.val⟩, .guarded condition.property branch.property⟩
  | _ => none

/-- Both witnesses must still be live. Contents check the flat-list domain;
identity itself is address equality, never value or origin equality. -/
def compare (heap : Heap) (different : Bool) (left right : Value) : Except Failure Bool := do
  let .flatList lhs := left | throw .unsupportedEqualityOperands
  let .flatList rhs := right | throw .unsupportedEqualityOperands
  let _ ← contents heap left
  let _ ← contents heap right
  return (lhs.address == rhs.address) != different

/-- Read left and right exactly once, retaining all reached allocations on
failure. This is the same preparation as for the list-slice chain. -/
def Test.evaluate (globals : GlobalLookup) (test : Test) : EStateM Failure Heap Bool := do
  let frame : Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  let lhs ← readListSliceOperand Preparation.ordinary globals frame test.left
  let rhs ← readListSliceOperand Preparation.ordinary globals frame test.right
  fun heap => withHeap heap (compare heap test.different lhs rhs)

/-- The only branch is a checked exception construction; its lookup uses the
reached heap and never runs on a false test or a test error. -/
def Guard.execute {scope : Scope} (globals : GlobalLookup) (classify : Value → ExceptionalTry.RaiseValue)
    (asText : Value → Option Core.Text) (guard : Guard scope) (heap : Heap) : EStateM.Result Failure Heap Unit :=
  match guard.condition.evaluate globals heap with
  | .error failure reached => .error failure reached
  | .ok false reached => .ok () reached
  | .ok true reached => .error
      ((guard.branch.error (reached.lookupGlobal globals) classify asText).elim .unsupportedPreparedCall .defined) reached

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ListIdentity
