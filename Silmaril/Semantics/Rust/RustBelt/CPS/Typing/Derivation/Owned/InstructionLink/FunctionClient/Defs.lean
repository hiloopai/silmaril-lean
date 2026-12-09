module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkFunctionClient

open Lifetime

def scheme : FunctionScheme 1 :=
  .forLifetimes (m := 1) ⟨#v[.unique (.bound 0) .integer], .unique (.bound 0) .integer, []⟩

def view (κ : Lft) : Expr × Slot := (.var "view", .unique κ .integer)

def seed : Expr × Slot := (.var "seed", .value .integer)

/-- The function's argument and result each generate the same outlives edge. -/
def callExternal (call borrow : Lft) : ExternalCtx := [(call, borrow), (call, borrow)]

def store : Expr := .write .na1 (.var "view") (.var "seed")

/-- The instruction uses the borrowed argument at the selected caller
lifetime. The fresh call lifetime is its local source of aliveness. -/
def storeDecl (selected : Vector Lft 1) (call : Lft) : InstructionDecl where
  scope := ["view", "seed"]
  external := callExternal call selected[0]
  localCtx := [(call, [])]
  input := [view selected[0], seed]
  rhs := store
  output := capturedOutput [view selected[0]]
  closed := by decide
  inputScoped := by
    intro entry mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .var (by decide)
    · cases List.mem_singleton.mp mem
      exact .var (by decide)
  outputScoped := by
    intro path mem
    have eq : path = .var "view" := by
      simpa [capturedOutput, ContextTemplate.captures, TemplatePath.captured, view] using mem
    rw [eq]
    exact .var (by decide)

def family : InstructionFamily := ⟨1, scheme, storeDecl⟩

def imports : InstructionImports := { families := [family] }

def callee : Expr :=
  .letIn (.named "view") (.read .na1 (.var "arg")) <|
  .letIn .anon store <|
  .letIn .anon (.write .na1 (.var "arg") (.var "view")) <|
  .app (.var "calleeReturn") [.var "arg"]

def declaration : FunctionIntro 1 := ⟨"self", "calleeReturn", #v["arg"], scheme, callee⟩

def frame : Expr × Slot := (.var "frame", .whole (.uninit 2))

def cleanup : Expr :=
  .letIn (.named "returnedView") (.read .na1 (.var "returned")) <|
  .letIn .anon (deleteExpr 1 (.var "returned")) <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "owner")) <|
  .letIn .anon (deleteExpr 2 frame.1) <|
  .letIn (.named "exit") (newExpr 0) <|
  .app (.var "ret") [.var "exit"]

def invoke : Expr :=
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "owner") (newExpr 1) <|
  .letIn (.named "initial") (.lit (.int 17)) <|
  .letIn .anon (.write .na1 (.var "owner") (.var "initial")) <|
  .letIn (.named "argument") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "argument") (.var "owner")) <|
  Typing.letCall (.var "run") [.var "argument"] (.named "returned") cleanup

def code : Expr :=
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "seed") (.lit (.int 41)) <|
  .letIn (.named "run") declaration.expr invoke

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkFunctionClient
