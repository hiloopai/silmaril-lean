module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Packed.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.GetMut.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs

/-!
Frozen [`refcell_code.v:83–117`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refcell_code.v#L83-117)
(SHA-256 `5417678cc9c758527a954bbfe45c5beb694543fd4cd5b7adbee452ff93d08e60`).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.OFE Lifetime Packed Shared.UniqueRef
open scoped PosCommMonoidLike

def refcellGetMutWrite (ret x base : Expr) : Expr :=
  .letIn .anon (.write .na1 x (productOffsetPath base 1)) (.app ret [x])

def refcellGetMutBody (ret x : Expr) : Expr :=
  .letIn (.named "x'") (.read .na1 x) (refcellGetMutWrite ret x (.var "x'"))

/-- Reuse the one-cell argument box for the payload pointer. -/
def refcellGetMut : Value :=
  .recursive .anon [.named "return", .named "x"] (refcellGetMutBody (.var "return") (.var "x")) rfl

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]

noncomputable def refcellGetMutParams (ty : PackedType GF) (wf : TyWf ty) (α : Lft) :
    FunctionParams GF 1 :=
  cellUnaryParams (packedUniqueRef α (refcellType ty)) (packedUniqueRef α ty)
    (cellUniqueRefWf α (refcellType ty) (refcellWf ty wf)) (cellUniqueRefWf α ty wf)

noncomputable def refcellGetMutType (ty : PackedType GF) (wf : TyWf ty) : PackedType GF :=
  cellFunctionType (refcellGetMutParams ty wf)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
