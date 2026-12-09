module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient

def tagged : Layout := .sum [.unit]

def first : Layout := .sum [.unit, .unit]

def fields : List Layout := [first, .unit, tagged]

def inputVariants : List Layout := [.unit, tagged]

/-- A single bound caller lifetime appears in the product input and field result. -/
def scheme : FunctionScheme 1 :=
  .forLifetimes (m := 1) ⟨#v[.unique (.bound 0) (.product fields)], .unique (.bound 0) tagged, []⟩

/-- Move the product view out of the input box, project the field at offset
one, and reuse the wrapper for the returned view. -/
def projectField : Expr :=
  .letIn (.named "product") (.read .na1 (.var "input")) <|
  .letIn (.named "field") (productOffsetPath (.var "product") 1) <|
  .letIn .anon (.write .na1 (.var "input") (.var "field")) <|
  .app (.var "calleeReturn") [.var "input"]

def cleanup : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 2 (.var "owner")) <|
  .letIn .anon (deleteExpr 3 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- Read the returned field while its caller lifetime is live. -/
def inspectResult : Expr :=
  .letIn (.named "returned") (.read .na1 (.var "result")) <|
  .letIn .anon (deleteExpr 1 (.var "result")) <|
  .case (.read .na1 (.var "returned")) [cleanup]

def borrowAndCall : Expr :=
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "arg") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "arg") (.var "owner")) <|
  Typing.letCall (.var "project") [.var "arg"] (.named "result") inspectResult

/-- The unit arm exposes a tag slice, a zero-width payload, and one padding
cell. Give the two occupied cells distinct tags and keep the packed product. -/
def initFieldSlices (next : Expr) : Expr :=
  .letIn .anon (sumUnitExpr 1 (productOffsetPath (.var "owner") 0)) <|
  .letIn .anon (sumUnitExpr 0 (productOffsetPath (.var "owner") 1)) next

def initFields : Expr := initFieldSlices borrowAndCall

/-- Set up the same initialized product and separate allocation for both clients. -/
def withProduct (next : Expr) : Expr :=
  .letIn (.named "frame") (newExpr 3) <|
  .letIn (.named "owner") (newExpr 2) <|
  .letIn .anon (sumUnitExpr 0 (.var "owner")) <|
  .case (.read .na1 (.var "owner")) [initFieldSlices next,
    .letIn .anon (deleteExpr 2 (.var "owner")) <|
    .letIn .anon (deleteExpr 3 (.var "frame")) <|
    .letIn (.named "unit") (newExpr 0) <|
    .app (.var "return") [.var "unit"]]

def projectedCallBody : Expr :=
  .letIn (.named "project") (.recursive .anon [.named "calleeReturn", .named "input"] projectField)
    (withProduct borrowAndCall)

/-- After ending the short lifetime, read the restored field directly at
offset one. Its siblings are still owned by the long borrow. -/
def inspectRestoredField : Expr :=
  .letIn .anon endLifetimeExpr <|
  .case (.read .na1 (productOffsetPath (.var "owner") 1)) [cleanup]

/-- The call receives and returns the short field view at external index
zero. The parent field, siblings, and original owner stay with the caller. -/
def reborrowAndCall : Expr :=
  .letIn .anon newLifetimeExpr <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "arg") (newExpr 1) <|
  .letIn (.named "shortView") (productOffsetPath (.var "owner") 1) <|
  .letIn .anon (.write .na1 (.var "arg") (.var "shortView")) <|
  Typing.letCall (.var "project") [.var "arg"] (.named "result")
    (useInstantiatedResult "result" "returned" inspectRestoredField)

/-- A capture-free ordinary CPS callee forwards its boxed argument to the
result continuation. Its input and result use the same external index. -/
def reborrowCallBody : Expr :=
  .letIn (.named "project") (.recursive .anon [.named "calleeReturn", .named "input"]
    (.app (.var "calleeReturn") [.var "input"])) (withProduct reborrowAndCall)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient
