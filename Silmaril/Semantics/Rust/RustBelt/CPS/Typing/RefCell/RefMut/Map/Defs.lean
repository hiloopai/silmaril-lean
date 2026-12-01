module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Map.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.GetMut.Defs

/-!
Frozen exclusive map at
[`refmut_code.v:153–209`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refmut_code.v#L153-209)
(SHA-256 `dddf7af48d590d16f8342a96996135ffed8a1efd31b960755562a13ea16e006c`).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.OFE Lifetime Packed Shared.UniqueRef
open scoped PosCommMonoidLike

/-- The frozen wrappers execute the same CPS code. Their callback and guard
types determine which resources are transferred. -/
def refmutMap (f : Value) : Value := refMap f

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def refmutMapCallbackParams (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (κ : Lft) : FunctionParams GF 2 :=
  let src := packedUniqueRef κ input
  let dst := packedUniqueRef κ output
  let sw := cellUniqueRefWf κ input iw
  let dw := cellUniqueRefWf κ output ow
  ⟨fun call => ew.wfE ++ sw.wfE ++ ty_outlives_E ew call ++ ty_outlives_E sw call ++
    dw.wfE ++ ty_outlives_E dw call, #v[env, src], dst⟩

variable [ElemG GF (constOF RefCellGhost)]

noncomputable def refmutMapParams (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α : Lft) : FunctionParams GF 2 :=
  let src := refmutType α input
  let dst := refmutType α output
  let sw := refmutWf α input iw
  let dw := refmutWf α output ow
  ⟨fun call => sw.wfE ++ ew.wfE ++ ty_outlives_E sw call ++ ty_outlives_E ew call ++
    dw.wfE ++ ty_outlives_E dw call, #v[src, env], dst⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
