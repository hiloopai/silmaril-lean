module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.SelectedContinuationClient

def frame : Expr × Slot := (.var "frame", .whole (.uninit 2))
def data (name : String) : Expr × Slot := (.var name, .whole (.uninit 1))

/-- False needs just the captured frame. True also receives the allocated
box at argument zero, after the frame in the declared order. -/
def input (b : Bool) : ContextTemplate 2 :=
  [(.capture frame.1, frame.2)] ++ if b then [(.argument 0, .whole (.uninit 1))] else []

def paths (p : Expr) (b : Bool) : Vector Expr 2 := #v[p, (Typing.boolLiteral b).toExpr]

def allocate : Expr :=
  .letIn (.named "fresh") (newExpr 1) <|
  .app (.var "loop") (paths (.var "fresh") true).toList

def dispose : Expr :=
  .letIn .anon (deleteExpr 1 (.var "data")) <|
  .letIn .anon (deleteExpr 2 frame.1) <|
  .letIn (.named "exit") (newExpr 0) <|
  .app (.var "ret") [.var "exit"]

def arms : Bool → Expr
  | false => allocate
  | true => dispose

def code : Expr :=
  .letIn (.named "frame") (newExpr 2) <|
  .letCont (.named "loop") [.named "data", .named "flag"]
    (.case (.var "flag") [arms false, arms true])
    (.app (.var "loop") (paths (.lit .poison) false).toList)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.SelectedContinuationClient
