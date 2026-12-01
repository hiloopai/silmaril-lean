module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationBoxAccess

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [`type_assign_instr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L192-208).
Evaluate the destination first, then store a value with linear ownership. -/
theorem type_assign_one_instr (E : ExternalCtx) (L : LocalCtx)
    (input own output : Ownership GF) (access : ⊢ typedWrite E L input 1 own output)
    (p rhs : Expr) :
    ⊢ typedInstruction E L [.hasty p input, .hasty rhs own]
      (.write .na1 p rhs) (fun _ => [.hasty p output]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.type_assign_one_instr E L input own output
    access p rhs

/-- Frozen [`type_deref_instr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L218-233).
Perform the one-cell read and return the accessor's exact source state plus
the loaded value's linear ownership. -/
theorem type_deref_one_instr (E : ExternalCtx) (L : LocalCtx)
    (input own output : Ownership GF) (sized : OwnershipHasSize own 1)
    (access : ⊢ typedRead E L input own output) (p : Expr) :
    ⊢ typedInstruction E L [.hasty p input] (.read .na1 p)
      (fun v => [.hasty p output, .hasty v.toExpr own]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.type_deref_one_instr E L input own output
    sized access p

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
