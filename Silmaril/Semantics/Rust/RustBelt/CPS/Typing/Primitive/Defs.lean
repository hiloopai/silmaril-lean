module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Packed Shared

/-- The integer operators with instruction typing rules in frozen
[`int.v:42–85`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/int.v#L42-85).
Each denotes an existing CPS operator. -/
inductive IntOp where
  | plus
  | minus
  | le

def IntOp.binOp : IntOp → BinOp
  | .plus => .plus
  | .minus => .minus
  | .le => .le

def IntOp.resultOwnership {GF : BundledGFunctors} : IntOp → Ownership GF
  | .plus | .minus => integerOwnership
  | .le => boolOwnership

def boolLiteral (b : Bool) : Value := .lit (.int (if b then 1 else 0))

variable {GF : BundledGFunctors} [TypeG GF]

/-- The one-cell integer uses the existing fractured sharing interpretation. -/
def intLayout : FracturedCopyLayout GF :=
  ⟨1, integerOwnership, integer_ownership_has_size, integerOwnership_persistent⟩

noncomputable def intPacked : PackedType GF :=
  packPointee (copyLayoutSharing intLayout) 1 intLayout.own_size

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
