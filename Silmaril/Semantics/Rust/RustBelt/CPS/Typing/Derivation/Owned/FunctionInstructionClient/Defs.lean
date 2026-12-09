module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionInstructionClient

def scheme : FunctionScheme 0 := .fixed ⟨#v[], .owned .integer, []⟩

def captures : Context :=
  [(.var "number", .value .integer), (.var "flag", .value .boolean)]

def yieldInteger (number : String) : Expr :=
  .letIn (.named "result") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "result") (.var number)) <|
  .app (.var "calleeReturn") [.var "result"]

def code : Expr :=
  .case (.var "flag") [
    .letIn (.named "zero") (.lit (.int 0)) (yieldInteger "zero"),
    yieldInteger "number"]

def function : FunctionIntro 0 := ⟨"self", "calleeReturn", #v[], scheme, code⟩

def worker : Expr := Typing.callTo (.var "run") [] (.var "childReturn")

def parent : Expr :=
  .letIn (.named "unit") (newExpr 0) (.app (.var "return") [.var "unit"])

/-- The function instruction captures two reusable values before the
fork. The child invokes it, using the Boolean and integer in its body. -/
def body : Expr :=
  .letIn (.named "flag") (Typing.boolLiteral true).toExpr <|
  .letIn (.named "number") (.lit (.int 37)) <|
  .letIn (.named "run") function.expr <|
  .letIn .anon (.fork (forkChild "childReturn" 1 worker)) parent

def capturedCode : Expr :=
  (code.subst "flag" (Typing.boolLiteral true).toExpr).subst "number" (.lit (.int 37))

def closedFunction : Value :=
  .recursive (.named "self") [.named "calleeReturn"] capturedCode rfl

def childExit : Value :=
  .recursive (.named "childReturn") [.named "result"]
    (.letIn .anon (deleteExpr 1 (.var "result")) (.lit .poison)) rfl

def capturedBranch : Expr :=
  ((yieldInteger "number").subst "number" (.lit (.int 37))).subst "calleeReturn" (endCallCont childExit).toExpr

def afterFork : Expr := .letIn .anon (.lit .poison) (parent.subst "return" exitCont.toExpr)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionInstructionClient
