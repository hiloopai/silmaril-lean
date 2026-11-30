module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.OFE Packed
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]

/-- Frozen [`ref_code.v:112–144`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/ref_code.v#L112-144).
A shared borrow of the reader guard returns a shared borrow of its pointee. -/
theorem ref_deref_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refDeref (functionOwnership (refDerefParams ty wf)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ref_deref_type ty wf

/-- Frozen [`refmut_code.v:14–54`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refmut_code.v#L14-54).
A shared borrow of the writer guard returns a shared borrow of its pointee. -/
theorem refmut_deref_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refmutDeref (functionOwnership (refmutDerefParams ty wf)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refmut_deref_type ty wf

/-- Frozen [`refmut_code.v:57–101`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refmut_code.v#L57-101).
A unique borrow of the writer guard returns a unique borrow of its pointee. -/
theorem refmut_derefmut_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refmutDerefMut (functionOwnership (refmutDerefMutParams ty wf)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refmut_derefmut_type ty wf

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
