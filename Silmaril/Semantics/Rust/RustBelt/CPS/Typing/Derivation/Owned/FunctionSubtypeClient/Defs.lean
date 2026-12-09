module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionSubtypeClient

open Lifetime

def leaf : CoreType := .layout .integer

def narrow {α : Type} : SignatureType α := .owned 1 (.layout .integer)
def wide {α : Type} : SignatureType α := .owned 1 (.layout (.product [.unit, .integer]))

def source (root : Lft) : FunctionScheme 1 :=
  .forLifetimes (m := 1) ⟨#v[.core wide], .core wide, [(.bound 0, .fixed root)]⟩

def target (root : Lft) : FunctionScheme 1 :=
  .forLifetimes (m := 2) ⟨#v[.core narrow], .core narrow,
    [(.bound 0, .bound 1), (.bound 1, .fixed root)]⟩

def callee : Expr :=
  .letIn (.named "moved") (newExpr 1) <|
  .letIn .anon (memcpyExpr (.var "moved") (.lit (.int 1)) (.var "input")) <|
  .letIn .anon (deleteExpr 1 (.var "input")) <|
  .app (.var "done") [.var "moved"]

def cleanup : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn (.named "ownedLeaf") (.read .na1 (.var "result")) <|
  .letIn .anon (deleteExpr 1 (.var "ownedLeaf")) <|
  .letIn .anon (deleteExpr 1 (.var "result")) <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- The argument owns a second allocation. The callee moves that ownership
to fresh storage and deletes the old box. The caller frees both remaining
allocations and its disjoint frame. -/
def body : Expr :=
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "leaf") (newExpr 1) <|
  .letIn (.named "initial") (.lit (.int 37)) <|
  .letIn .anon (.write .na1 (.var "leaf") (.var "initial")) <|
  .letIn (.named "arg") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "arg") (.var "leaf")) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "convert") (.recursive .anon [.named "done", .named "input"] callee) <|
  Typing.letCall (.var "convert") [.var "arg"] (.named "result") cleanup

/-- A bound lifetime in an owning pointer's nested pointee contributes
the inner well-formedness edge and the outer call outlives edge. -/
def nestedBorrowSignature (fixed : Lft) : FunctionSignature 1 (.indexed 1) :=
  let ty := SignatureType.owned 1 (.unique (.bound 0) (.shared (.fixed fixed) (.layout .integer)))
  ⟨#v[.core ty], .core ty, []⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionSubtypeClient
