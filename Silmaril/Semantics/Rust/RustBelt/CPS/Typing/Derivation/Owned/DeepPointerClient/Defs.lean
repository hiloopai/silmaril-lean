module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeepPointerClient

def leaf : CoreType := .layout .integer
def middle : CoreType := .owned 1 leaf
def original : NestedPointer := .ownedType 1 middle
def widened : Layout := .product [.unit, .integer]

/-- End the two lifetimes, move out each recovered owning pointer, and
delete the three allocations and the independent frame. -/
def finish : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn .anon endLifetimeExpr <|
  .letIn (.named "middleOwner") (.read .na1 (.var "outer")) <|
  .letIn (.named "leafOwner") (.read .na1 (.var "middleOwner")) <|
  .letIn .anon (deleteExpr 1 (.var "leafOwner")) <|
  .letIn .anon (deleteExpr 1 (.var "middleOwner")) <|
  .letIn .anon (deleteExpr 1 (.var "outer")) <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- Two frozen nested loads followed by a read of the final cell. -/
def inspect : Expr :=
  .letIn (.named "middleView") (.read .na1 (.var "outer")) <|
  .letIn (.named "leafView") (.read .na1 (.var "middleView")) <|
  .letIn (.named "value") (.read .na1 (.var "leafView")) finish

def body : Expr :=
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "leaf") (newExpr 1) <|
  .letIn (.named "initial") (.lit (.int 37)) <|
  .letIn .anon (.write .na1 (.var "leaf") (.var "initial")) <|
  .letIn (.named "middle") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "middle") (.var "leaf")) <|
  .letIn (.named "outer") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "outer") (.var "middle")) <|
  .letIn .anon newLifetimeExpr <|
  .letIn .anon newLifetimeExpr inspect

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeepPointerClient
