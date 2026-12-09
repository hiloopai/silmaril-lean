module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ConsequenceClient

def tagLayout : Layout := .sum [.unit, .unit]

def packedLayout : Layout := .product [.unit, tagLayout]

def offeredSlots : Vector Slot 2 :=
  #v[.whole (.initialized tagLayout), .whole (.uninit 2)]

def expectedSlots : Vector Slot 2 :=
  #v[.whole (.initialized packedLayout), .whole (.uninit 2)]

def exitBody : Expr :=
  .letIn (.named "unit") (newExpr 0) (.app (.var "return") [.var "unit"])

def disposeBody : Expr :=
  .letIn .anon (deleteExpr 2 (.var "spare")) <|
  .letIn .anon (deleteExpr 1 (.var "product")) exitBody

def directCleanup : Expr :=
  .letIn .anon (deleteExpr 1 (.var "tag")) <|
  .letIn .anon (deleteExpr 2 (.var "frame")) exitBody

/-- A branch jumps with a tagged allocation and its disjoint frame. The
lexical target accepts the first allocation as a product with a leading unit. -/
def body : Expr :=
  .letCont (.named "dispose") [.named "product", .named "spare"] disposeBody <|
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "tag") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 1 (.var "tag")) <|
  .letIn (.named "flag") (Typing.boolLiteral true).toExpr <|
  .case (.var "flag") [directCleanup, .app (.var "dispose") [.var "tag", .var "frame"]]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ConsequenceClient
