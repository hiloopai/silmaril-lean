module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

/-- The open form of frozen `call:` (notation.v:90–91). The unary
wrapper ends the callee's lifetime and then applies the existing target. -/
def callTo (p : Expr) (ps : List Expr) (k : Expr) : Expr :=
  .app p (.recursive .anon [.named "_r"]
    (.letIn .anon endLifetimeExpr (.app k [.var "_r"])) :: ps)

/-- The same open call to the continuation installed by frozen `letcall:`. -/
def letCallInvoke (p : Expr) (ps : List Expr) : Expr :=
  .app p (.recursive .anon [.named "_r"]
    (.letIn .anon endLifetimeExpr (.app (.var "_k") [.var "_r"])) :: ps)

/-- Frozen [`letcall:`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/notation.v#L90-94). -/
def letCall (p : Expr) (ps : List Expr) (b : Binder) (body : Expr) : Expr :=
  .letCont (.named "_k") [b] body (letCallInvoke p ps)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
