module

public import Silmaril.Cerberus.Bmc.GenericExtraction.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Semantics.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Extraction

open Silmaril.Cerberus.Bmc.GenericExtraction
open Silmaril.Cerberus.Bmc.Cat
open ExactRf.Semantics

/-- The typed constructor class carried by the return sidecar. It preserves the
constructor distinction needed by the installed `specified_Int`/`unspecified_Int`
join instead of reducing the result to an integer. -/
inductive ReturnValue where
  | specifiedInt (value : Int)
  | unspecifiedInt (ty : GuardBinding.Semantics.CType)
  deriving DecidableEq

/-- Decode only the loaded integer constructors exposed by the return evaluator. -/
def ReturnValue.ofValue : Value → Option ReturnValue
  | .loadedInt (.specified z) => some (.specifiedInt z)
  | .loadedInt (.unspecified ty) => some (.unspecifiedInt ty)
  | _ => none

/-- Compatibility wrapper. Existing callers keep using `ExecutionView`; this
extension records the checked report and typed return alongside it. -/
structure CheckedExecutionView (n : Nat) where
  execution : ExecutionView
  report : Report n
  returned : ReturnValue

def join {n : Nat} (view : ExecutionView) (report : Report n) (value : Value) :
    Option (CheckedExecutionView n) := do
  let returned ← ReturnValue.ofValue value
  return ⟨view, report, returned⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Extraction
