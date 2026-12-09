module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkLifetimeClient

open Lifetime

def owner : Expr := .var "owner"
def seed : Expr × Slot := (.var "seed", .value .integer)
def frame : Expr × Slot := (.var "frame", .whole (.uninit 2))
def view (κ : Lft) : Expr × Slot := (owner, .unique κ .integer)
def blocked (κ : Lft) : Expr × Slot := (owner, .blockedBox κ .integer)
def store : Expr := .write .na1 owner seed.1

/-- The store consumes the seed and returns the original unique view at the
fresh lifetime, with the outer lifetime still in the local context. -/
def storeDecl (outer κ : Lft) : InstructionDecl where
  scope := ["owner", "seed"]
  external := []
  localCtx := [(κ, []), (outer, [])]
  input := [view κ, seed]
  rhs := store
  output := capturedOutput [view κ]
  closed := by decide
  inputScoped := by
    intro entry mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .var (by decide)
    · cases List.mem_singleton.mp mem
      exact .var (by decide)
  outputScoped := by
    intro path mem
    have eq : path = owner := by
      simpa [capturedOutput, ContextTemplate.captures, TemplatePath.captured, view] using mem
    rw [eq]
    exact .var (by decide)

def imports (outer : Lft) : InstructionImports :=
  { lifetimeFamilies := [storeDecl outer] }

def cleanup : Expr :=
  .letIn .anon (deleteExpr 1 owner) <|
  .letIn .anon (deleteExpr 2 frame.1) <|
  .letIn (.named "exit") (newExpr 0) <|
  .app (.var "ret") [.var "exit"]

def code : Expr :=
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "owner") (newExpr 1) <|
  .letIn (.named "initial") (.lit (.int 17)) <|
  .letIn .anon (.write .na1 owner (.var "initial")) <|
  .letIn (.named "seed") (.lit (.int 41)) <|
  .letIn .anon newLifetimeExpr <|
  .letIn .anon store <|
  .letIn .anon endLifetimeExpr cleanup

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkLifetimeClient
