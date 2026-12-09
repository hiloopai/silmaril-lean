module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Subtype.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Packed Shared

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The simple type embedding of frozen
[`fn`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L23-38).
The singleton value carries the guarded body contract. Shared access
uses the same fractured singleton heap loan as other simple types. -/
noncomputable def packedFunction {A : Type} {n : Nat} (fp : A → FunctionParams GF n) : PackedType GF :=
  let layout : FracturedCopyLayout GF :=
    { size := 1
      own := functionOwnership fp
      own_size := by
        intro tid vs
        iunfold functionOwnership
        iintro ⟨%_, %_, %_, %_, %_, %eq, _⟩
        ipureintro
        exact congrArg List.length eq
      own_copy := by
        intro tid vs
        unfold functionOwnership
        infer_instance }
  packPointee (copyLayoutSharing layout) 1 layout.own_size

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
