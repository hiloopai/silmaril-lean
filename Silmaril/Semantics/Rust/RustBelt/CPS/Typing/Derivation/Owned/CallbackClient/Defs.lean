module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallbackClient

def tagged : Layout := .sum [.unit]

/-- The first index is the borrowed input and result. The second outlives it. -/
def callback : CallbackScheme :=
  .forLifetimes (m := 2) (.push .nil (.unique (.bound 0) tagged)) (.unique (.bound 0) tagged)
    [(.bound 0, .bound 1)]

abbrev callbackScheme : FunctionScheme 1 := callback.toScheme

def invokeScheme : FunctionScheme 1 :=
  .fixed { args := #v[.callback callback], result := .owned .unit }

def cleanup : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "owner")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "invokeReturn") [.var "unit"]

/-- Unbox the supplied function and call it at the created borrow lifetime.
The result continuation reads the returned view before recovering the owner. -/
def invokeBody : Expr :=
  .letIn (.named "received") (.read .na1 (.var "callbackBox")) <|
  .letIn .anon (deleteExpr 1 (.var "callbackBox")) <|
  .letIn (.named "owner") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "owner")) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "arg") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "arg") (.var "owner")) <|
  Typing.letCall (.var "received") [.var "arg"] (.named "result")
    (useInstantiatedResult "result" "returned" cleanup)

/-- Both functions are capture-free. The only route to the callback from
the receiving body is its boxed parameter. -/
def body : Expr :=
  .letIn (.named "callback") (.recursive .anon [.named "calleeReturn", .named "input"] returnedBorrowFunctionBody) <|
  .letIn (.named "invoke") (.recursive .anon [.named "invokeReturn", .named "callbackBox"] invokeBody) <|
  .letIn (.named "inputBox") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "inputBox") (.var "callback")) <|
  Typing.letCall (.var "invoke") [.var "inputBox"] (.named "result")
    (.app (.var "return") [.var "result"])

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallbackClient
