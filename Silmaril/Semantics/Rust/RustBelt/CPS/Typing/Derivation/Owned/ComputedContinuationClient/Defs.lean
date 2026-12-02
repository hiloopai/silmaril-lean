module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ComputedContinuationClient

def fields : List Layout := [.unit, .integer]
def packed : Slot := .whole (.initialized (.product fields))
def box (name : String) : Expr × Slot := (.var name, packed)

/-- False receives the whole packed box. True receives its ordered fields,
which retain the exact freeability for merging and deleting that box. -/
def demand : Bool → ContextTemplate 2
  | false => [(.argument 0, packed)]
  | true => [(.offset (.argument 0) 0, .slice 1 (.initialized .unit)),
      (.offset (.argument 0) 0, .slice 1 (.initialized .integer))]

def args (name : String) : Vector Expr 2 := #v[.var name, .var "flag"]

def compareJump (name : String) (left right : Int) : Expr :=
  .letIn (.named "left") (.lit (.int left)) <|
  .letIn (.named "right") (.lit (.int right)) <|
  .letIn (.named "flag") (.binOp .le (.var "left") (.var "right")) <|
  .app (.var "loop") (args name).toList

def finish : Expr :=
  .letIn .anon (deleteExpr 1 (.var "data")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "ret") [.var "unit"]

def arms : Bool → Expr
  | false => compareJump "data" 0 1
  | true => finish

def start : Expr :=
  .letIn (.named "p") (newExpr 1) <|
  .letIn (.named "initial") (.lit (.int 17)) <|
  .letIn .anon (.write .na1 (.var "p") (.var "initial")) <|
  compareJump "p" 1 0

def code : Expr :=
  .letCont (.named "loop") [.named "data", .named "tag"]
    (.case (.var "tag") [arms false, arms true]) start

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ComputedContinuationClient
