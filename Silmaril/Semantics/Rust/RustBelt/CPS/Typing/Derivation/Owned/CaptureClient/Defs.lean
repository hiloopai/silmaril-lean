module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaptureClient

def variants : List Layout := [.unit, .unit]
def flagType : Layout := .sum variants
def scheme : FunctionScheme 1 :=
  .fixed { args := #v[.owned flagType], result := .owned flagType }

def finishCode : Expr :=
  .recursive .anon [.named "calleeReturn", .named "input"] moveBoxFunctionBody

/-- Dispatch to the captured function on tag zero. -/
def baseArm : Expr :=
  Typing.letCall (.var "finish") [.var "flag"] (.named "done")
    (.app (.var "calleeReturn") [.var "done"])

/-- After lexical substitution, the base arm calls the captured helper code. -/
theorem base_arm_uses_capture :
    baseArm.subst "finish" finishCode =
      Typing.letCall finishCode [.var "flag"] (.named "done")
        (.app (.var "calleeReturn") [.var "done"]) := rfl

def recursiveArm : Expr :=
  .letIn .anon (deleteExpr 1 (.var "flag")) <|
  .letIn (.named "baseFlag") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "baseFlag")) <|
  Typing.letCall (.var "self") [.var "baseFlag"] (.named "again")
    (.app (.var "calleeReturn") [.var "again"])

def recursiveBody : Expr :=
  .case (.read .na1 (.var "flag")) [baseArm, recursiveArm]

def recursiveCode : Expr :=
  .recursive (.named "self") [.named "calleeReturn", .named "flag"] recursiveBody

/-- The parameter named flag shadows the caller's separate allocation. -/
theorem caller_flag_shadowed (v : Value) :
    recursiveCode.subst "flag" v.toExpr = recursiveCode := rfl

def cleanup : Expr :=
  .letIn .anon (deleteExpr 1 (.var "final")) <|
  .letIn .anon (deleteExpr 2 (.var "flag")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- Introduce the helper, a disjoint two-cell allocation, and the closure
capturing the helper. -/
def withRecursiveCapture (tail : Expr) : Expr :=
  .letIn (.named "finish") finishCode <|
  .letIn (.named "flag") (newExpr 2) <|
  .letIn (.named "run") recursiveCode tail

/-- Use the function in the base arm and again from its retained caller slot.
The helper moves the input into fresh storage and frees its old allocation. -/
def body : Expr :=
  withRecursiveCapture <|
  .letIn (.named "start") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 1 (.var "start")) <|
  Typing.letCall (.var "run") [.var "start"] (.named "result")
    (Typing.letCall (.var "finish") [.var "result"] (.named "final") cleanup)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaptureClient
