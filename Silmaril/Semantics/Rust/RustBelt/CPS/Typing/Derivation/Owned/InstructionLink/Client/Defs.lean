module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkClient

open Iris Lifetime

def box : Expr := .var "p"
def result : Expr := .var "result"
def full : Slot := .whole (.initialized .integer)
def vacant : Slot := .whole (.uninit 1)
def integer : Slot := .value .integer
def frame : Expr × Slot := (.var "frame", .whole (.uninit 2))

def readDecl (localL : LocalCtx) : InstructionDecl where
  scope := ["p"]
  external := []
  localCtx := localL
  input := [(box, full)]
  rhs := .read .na1 box
  output := [(.capture box, vacant), (.argument 0, integer)]
  closed := by decide
  inputScoped := by
    intro entry mem
    cases List.mem_singleton.mp mem
    exact .var (by decide)
  outputScoped := by
    intro path mem
    have eq : path = box := by
      simpa [ContextTemplate.captures, TemplatePath.captured] using mem
    rw [eq]
    exact .var (by decide)

def storeDecl (localL : LocalCtx) : InstructionDecl where
  scope := ["p", "result"]
  external := []
  localCtx := localL
  input := [(box, vacant), (result, integer)]
  rhs := .write .na1 box result
  output := capturedOutput [(box, full)]
  closed := by decide
  inputScoped := by
    intro entry mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .var (by decide)
    · cases List.mem_singleton.mp mem
      exact .var (by decide)
  outputScoped := by
    intro path mem
    have eq : path = box := by
      simpa [capturedOutput, ContextTemplate.captures, TemplatePath.captured] using mem
    rw [eq]
    exact .var (by decide)

def imports (κ : Lft) : InstructionImports :=
  ([readDecl [(κ, [])], storeDecl [(κ, [])]] : List InstructionDecl)

def flag (name : String) : Expr × Slot := (.var name, .value .boolean)

def loopInput : ContextTemplate 2 :=
  [(.argument 0, full), (.capture frame.1, frame.2), (.argument 1, .value .boolean)]

def loopArgs (p flag : String) : Vector Expr 2 := #v[.var p, .var flag]

def retry : Expr :=
  .letIn (.named "ready") (Typing.boolLiteral true).toExpr <|
  .app (.var "loop") (loopArgs "p" "ready").toList

def finish : Expr :=
  .letIn (.named "result") (.read .na1 box) <|
  .letIn .anon (.write .na1 box result) <|
  .letIn .anon (deleteExpr 1 box) <|
  .letIn .anon (deleteExpr 2 frame.1) <|
  .letIn (.named "exit") (newExpr 0) <|
  .app (.var "ret") [.var "exit"]

def loop : Expr := .case (.var "flag") [retry, finish]

def invoke : Expr :=
  .letIn (.named "box") (newExpr 1) <|
  .letIn (.named "initial") (.lit (.int 17)) <|
  .letIn .anon (.write .na1 (.var "box") (.var "initial")) <|
  .letIn (.named "start") (Typing.boolLiteral false).toExpr <|
  .app (.var "loop") (loopArgs "box" "start").toList

def code : Expr :=
  .letIn (.named "frame") (newExpr 2) <|
  .letCont (.named "loop") [.named "p", .named "flag"] loop invoke

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkClient
