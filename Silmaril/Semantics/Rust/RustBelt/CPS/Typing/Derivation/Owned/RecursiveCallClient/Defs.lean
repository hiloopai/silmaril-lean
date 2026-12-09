module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveCallClient

def tagged : Layout := .sum [.unit]
def flags : List Layout := [.unit, .unit]

/-- The ordered inputs are a boxed flag and a boxed unique view. The
result keeps the same bound lifetime and pointee as the second input. -/
def scheme : FunctionScheme 2 :=
  .forLifetimes (m := 1)
    { args := #v[.owned (.sum flags), .unique (.bound 0) tagged]
      result := .unique (.bound 0) tagged }

def baseArm : Expr :=
  .letIn .anon (deleteExpr 1 (.var "flag")) <|
  .app (.var "calleeReturn") [.var "viewBox"]

/-- Tag 1 takes the self call. The new flag carries tag 0, so that call
returns from the base arm with the same unique input box. -/
def recursiveArm : Expr :=
  .letIn .anon (deleteExpr 1 (.var "flag")) <|
  .letIn (.named "baseFlag") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "baseFlag")) <|
  Typing.letCall (.var "self") [.var "baseFlag", .var "viewBox"] (.named "again")
    (.app (.var "calleeReturn") [.var "again"])

def recursiveBody : Expr :=
  .case (.read .na1 (.var "flag")) [baseArm, recursiveArm]

def cleanup : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "owner")) <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- The main calls with flag 1. Its blocked owner and disjoint allocation
stay in the result frame while the boxed view passes through the self call. -/
def body : Expr :=
  .letIn (.named "run") (.recursive (.named "self")
    [.named "calleeReturn", .named "flag", .named "viewBox"] recursiveBody) <|
  .letIn (.named "owner") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "owner")) <|
  .letIn (.named "frame") (newExpr 2) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "arg") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "arg") (.var "owner")) <|
  .letIn (.named "flag") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 1 (.var "flag")) <|
  Typing.letCall (.var "run") [.var "flag", .var "arg"] (.named "result")
    (useInstantiatedResult "result" "returned" cleanup)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveCallClient
