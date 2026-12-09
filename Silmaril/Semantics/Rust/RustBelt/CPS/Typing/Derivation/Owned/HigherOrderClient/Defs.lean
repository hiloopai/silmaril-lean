module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.HigherOrderClient

def wide : Layout := .product [.unit, .integer]

/-- The function that runs at the eventual indirect call. Its source
contract quantifies two lifetimes and requires the second to outlive the first. -/
def supplied : CallbackScheme :=
  .forLifetimes (m := 2) (.push .nil (.owned wide)) (.owned wide) [(.bound 0, .bound 1)]

/-- The relay's own contract uses one lifetime. Specialization supplies it
in both positions of the original contract. -/
def throughRelay : CallbackScheme :=
  .forLifetimes (m := 1) (.push .nil (.owned .integer)) (.owned wide)

abbrev suppliedScheme : FunctionScheme 1 := supplied.toScheme
abbrev throughRelayScheme : FunctionScheme 1 := throughRelay.toScheme

def returned : CallbackScheme := .fixed (.push .nil (.owned .integer)) (.owned .integer)

abbrev returnedScheme : FunctionScheme 1 := returned.toScheme

def relaySource : FunctionScheme 1 :=
  .fixed ⟨#v[.callback throughRelay], .callback throughRelay, []⟩

def relayTarget : FunctionScheme 1 :=
  .fixed ⟨#v[.callback supplied], .callback returned, []⟩

def relayBody : Expr := .app (.var "done") [.var "input"]

/-- The supplied function moves its argument into freshly allocated storage. -/
def suppliedBody : Expr :=
  .letIn (.named "moved") (newExpr 1) <|
  .letIn .anon (memcpyExpr (.var "moved") (.lit (.int 1)) (.var "input")) <|
  .letIn .anon (deleteExpr 1 (.var "input")) <|
  .app (.var "done") [.var "moved"]

def invokeReturned : Expr :=
  .letIn (.named "received") (.read .na1 (.var "resultBox")) <|
  .letIn .anon (deleteExpr 1 (.var "resultBox")) <|
  .letIn (.named "arg") (newExpr 1) <|
  .letIn (.named "number") (.lit (.int 23)) <|
  .letIn .anon (.write .na1 (.var "arg") (.var "number")) <|
  Typing.letCall (.var "received") [.var "arg"] (.named "result") <|
    .letIn .anon (deleteExpr 1 (.var "result")) <|
    .letIn .anon (deleteExpr 2 (.var "frame")) <|
    .letIn (.named "unit") (newExpr 0) <|
    .app (.var "return") [.var "unit"]

/-- Relay a boxed function through an adapted argument and result contract.
The final call can reach the supplied function only through the returned box. -/
def body : Expr :=
  .letIn (.named "provided") (.recursive .anon [.named "done", .named "input"] suppliedBody) <|
  .letIn (.named "relay") (.recursive .anon [.named "done", .named "input"] relayBody) <|
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "inputBox") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "inputBox") (.var "provided")) <|
  Typing.letCall (.var "relay") [.var "inputBox"] (.named "resultBox") invokeReturned

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.HigherOrderClient
