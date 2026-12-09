module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeclaredCallClient

def tagged : Layout := .sum [.unit]

/-- Index 0 outlives index 1. Both lifetimes also appear in the boxed argument types. -/
def signature : FunctionSignature 2 (.indexed 2) where
  args := #v[.unique (.bound 0) tagged, .unique (.bound 1) tagged]
  result := .unique (.bound 0) tagged
  declaredOutlives := [(.bound 1, .bound 0)]

def scheme : FunctionScheme 2 := .forLifetimes signature

def returnRecovered : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (.write .na1 (.var "longInput") (.var "longView")) <|
  .app (.var "calleeReturn") [.var "longInput"]

/-- Reborrow the long input under a local child of the shorter external
lifetime. End the local child to recover the parent view and return its box. -/
def calleeBody : Expr :=
  .letIn (.named "longView") (.read .na1 (.var "longInput")) <|
  .letIn .anon (deleteExpr 1 (.var "shortInput")) <|
  .letIn .anon newLifetimeExpr <|
  .case (.read .na1 (.var "longView")) [returnRecovered]

def finish : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "shortOwner")) <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "longOwner")) <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- The caller's short lifetime declares the long lifetime as its parent.
Both owners and a disjoint allocation stay in the caller's result frame. -/
def body : Expr :=
  .letIn (.named "reborrow") (.recursive .anon [.named "calleeReturn", .named "longInput", .named "shortInput"] calleeBody) <|
  .letIn (.named "longOwner") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "longOwner")) <|
  .letIn (.named "shortOwner") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "shortOwner")) <|
  .letIn (.named "frame") (newExpr 2) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "longArg") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "longArg") (.var "longOwner")) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "shortArg") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "shortArg") (.var "shortOwner")) <|
  Typing.letCall (.var "reborrow") [.var "longArg", .var "shortArg"] (.named "result")
    (useInstantiatedResult "result" "returned" finish)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeclaredCallClient
