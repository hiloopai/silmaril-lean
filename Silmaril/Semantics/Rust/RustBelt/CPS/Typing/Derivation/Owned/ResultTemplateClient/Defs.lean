module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ResultTemplateClient

def fields : List Layout := [.unit, .integer]

def scheme : FunctionScheme 1 :=
  .fixed ⟨#v[.owned (.product fields)], .owned (.product fields), []⟩

def frame : Expr × Slot := (.var "frame", .whole (.uninit 1))

/-- The unary result supplies two ordered product slices. The captured
allocation is a separate entry between them. -/
def input : ContextTemplate 1 :=
  [(.offset (.argument 0) 0, .slice 1 (.initialized .unit)),
    (.capture frame.1, frame.2),
    (.offset (.argument 0) 0, .slice 1 (.initialized .integer))]

def receive : Expr :=
  .letIn (.named "updated") (.lit (.int 41)) <|
  .letIn .anon (.write .na1 (productOffsetPath (.var "answer") 0) (.var "updated")) <|
  .letIn .anon (deleteExpr 1 (.var "answer")) <|
  .letIn .anon (deleteExpr 1 (.var "frame")) <|
  .letIn (.named "exit") (newExpr 0) <|
  .app (.var "return") [.var "exit"]

def calleeBody : Expr := .app (.var "calleeReturn") [.var "box"]

def body : Expr :=
  .letIn (.named "frame") (newExpr 1) <|
  .letCont (.named "accept") [.named "answer"] receive <|
  .letIn (.named "callee") (.recursive .anon [.named "calleeReturn", .named "box"] calleeBody) <|
  .letIn (.named "arg") (newExpr 1) <|
  .letIn (.named "initial") (.lit (.int 23)) <|
  .letIn .anon (.write .na1 (.var "arg") (.var "initial")) <|
  Typing.callTo (.var "callee") [.var "arg"] (.var "accept")

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ResultTemplateClient
