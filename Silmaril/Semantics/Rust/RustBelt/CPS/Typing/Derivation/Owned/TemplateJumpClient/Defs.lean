module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.TemplateJumpClient

def fields : List Layout := [.unit, .integer]

def frame : Expr × Slot := (.var "frame", .whole (.uninit 1))

def input : ContextTemplate 3 :=
  [(.offset (.argument 0) 0, .slice 1 (.initialized .unit)),
    (.capture frame.1, frame.2),
    (.offset (.argument 0) 0, .slice 1 (.initialized .integer)),
    (.argument 1, .value .boolean)]

def jumpPaths (data flag : String) : Vector Expr 3 :=
  #v[.var data, .var flag, productOffsetPath (.var data) 0]

def retry : Expr :=
  .letIn (.named "ready") (Typing.boolLiteral true).toExpr <|
  .app (.var "loop") (jumpPaths "data" "ready").toList

def finish : Expr :=
  .letIn .anon (deleteExpr 1 (.var "data")) <|
  .letIn .anon (deleteExpr 1 (.var "frame")) <|
  .letIn (.named "exit") (newExpr 0) <|
  .app (.var "return") [.var "exit"]

def loop : Expr := .case (.var "flag") [retry, finish]

def body : Expr :=
  .letIn (.named "frame") (newExpr 1) <|
  .letCont (.named "loop") [.named "data", .named "flag", .named "offset"] loop <|
  .letIn (.named "source") (newExpr 1) <|
  .letIn (.named "initial") (.lit (.int 23)) <|
  .letIn .anon (.write .na1 (.var "source") (.var "initial")) <|
  .letIn (.named "start") (Typing.boolLiteral false).toExpr <|
  .app (.var "loop") (jumpPaths "source" "start").toList

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.TemplateJumpClient
