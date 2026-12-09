module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.BI Shared

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen [`uninit_1`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uninit.v#L9-11).
One cell has unrestricted contents and the simple-type sharing interpretation. -/
noncomputable def packedUninitCell : PackedType GF :=
  let layout : FracturedCopyLayout GF :=
    ⟨1, uninitOwnership 1, fun _ _ => .rfl, fun _ _ => by unfold uninitOwnership; infer_instance⟩
  packPointee (copyLayoutSharing layout) 1 layout.own_size

/-- Frozen [`uninit0` and `uninit`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uninit.v#L16-48).
Use the cell-product representative. Its ownership is equivalent to exact
vector length and its sharing is the same per-cell product used by `uninit`. -/
noncomputable def packedUninit (width : Nat) : PackedType GF :=
  packedProduct (List.replicate width packedUninitCell)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
