module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.GetMut.Defs

/-!
The frozen closures expand `letalloc` according to
[`new_delete.v:44–48`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lib/new_delete.v#L44-48).
Their pair-indexed signatures use the empty declared context of
[`function.v:11–16`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L11-16),
with the argument and result well-formedness and outlives contexts.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.OFE Lifetime Packed Shared.UniqueRef
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]

def refDerefReturn (ret x r : Expr) : Expr :=
  .letIn .anon (deleteExpr 1 x) (.app ret [r])

def refDerefStore (ret x p r : Expr) : Expr :=
  .letIn .anon (.write .na1 r p) (refDerefReturn ret x r)

def refDerefAlloc (ret x p : Expr) : Expr :=
  .letIn (.named "r") (newExpr 1) (refDerefStore ret x p (.var "r"))

def refDerefLoad (ret x g : Expr) : Expr :=
  .letIn (.named "r'") (.read .na1 g) (refDerefAlloc ret x (.var "r'"))

/-- All three frozen dereference specs use the same two loads, one-cell
allocation and pointer store, argument deletion, and continuation. -/
def refDerefBody (ret x : Expr) : Expr :=
  .letIn (.named "x'") (.read .na1 x) (refDerefLoad ret x (.var "x'"))

def refDeref : Value :=
  .recursive .anon [.named "return", .named "x"] (refDerefBody (.var "return") (.var "x")) rfl

def refmutDeref : Value := refDeref

def refmutDerefMut : Value := refmutDeref

noncomputable def refDerefParams (ty : PackedType GF) (wf : TyWf ty) (ab : Lft × Lft) :
    FunctionParams GF 1 :=
  let (α, β) := ab
  let guard := refType β ty
  cellUnaryParams (sharedRef α guard) (sharedRef α ty)
    (sharedRefWf α guard (refWf β ty wf)) (sharedRefWf α ty wf)

noncomputable def refmutDerefParams (ty : PackedType GF) (wf : TyWf ty) (ab : Lft × Lft) :
    FunctionParams GF 1 :=
  let (α, β) := ab
  let guard := refmutType β ty
  cellUnaryParams (sharedRef α guard) (sharedRef α ty)
    (sharedRefWf α guard (refmutWf β ty wf)) (sharedRefWf α ty wf)

noncomputable def refmutDerefMutParams (ty : PackedType GF) (wf : TyWf ty) (ab : Lft × Lft) :
    FunctionParams GF 1 :=
  let (α, β) := ab
  let guard := refmutType β ty
  cellUnaryParams (packedUniqueRef α guard) (packedUniqueRef α ty)
    (cellUniqueRefWf α guard (refmutWf β ty wf)) (cellUniqueRefWf α ty wf)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
