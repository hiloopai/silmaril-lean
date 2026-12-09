module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionClient

def variants : List Layout := [.integer, .product [.integer, .integer]]

def choiceLayout : Layout := .sum variants

def finish : Expr :=
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

def readPayload : Expr :=
  .letIn (.named "loaded") (.read .na1 (sumPayloadPath (.var "choice"))) <|
  .letIn .anon (deleteExpr 3 (.var "choice")) finish

def deleteWhole : Expr := .letIn .anon (deleteExpr 3 (.var "choice")) finish

def arms : List (Expr × CaseMode) := [(readPayload, .split), (deleteWhole, .whole)]

/-- Inject an immediate integer into a sum with one cell of padding, select
the split branch, and read from its payload slice before deleting the sum. -/
def body : Expr :=
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "choice") (newExpr 3) <|
  .letIn (.named "literal") (.lit (.int 37)) <|
  .letIn (.named "carried") (.var "literal") <|
  .letIn .anon (sumAssignExpr 0 (.var "choice") (.var "carried")) <|
  .case (.read .na1 (.var "choice")) (arms.map Prod.fst)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionClient
