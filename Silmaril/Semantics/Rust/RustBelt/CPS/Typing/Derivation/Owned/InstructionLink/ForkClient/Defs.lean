module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Client.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkForkClient

open Iris Lifetime
open InstructionLinkClient (box result readDecl storeDecl frame)

/-- The child moves the integer out of the sent box, stores it back, and
returns the box to the fork's cleanup continuation. -/
def worker : Expr :=
  .letIn (.named "result") (.read .na1 box) <|
  .letIn .anon (.write .na1 box result) <|
  .app (.var "childReturn") [box]

/-- The parent uses only its retained allocation and its original return. -/
def parent : Expr :=
  .letIn .anon (deleteExpr 2 frame.1) <|
  .letIn (.named "exit") (newExpr 0) <|
  .app (.var "ret") [.var "exit"]

def code : Expr :=
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "p") (newExpr 1) <|
  .letIn (.named "initial") (.lit (.int 17)) <|
  .letIn .anon (.write .na1 box (.var "initial")) <|
  .letIn .anon (.fork (forkChild "childReturn" 1 worker)) parent

def imports (_ : Lft) : InstructionImports :=
  ([readDecl [], storeDecl []] : List InstructionDecl)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkForkClient
