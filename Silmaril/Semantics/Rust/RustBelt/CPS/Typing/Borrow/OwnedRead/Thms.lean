module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.OwnedRead

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [unique dereference of an owning pointer](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L86-106).
The returned inner loan preserves the original pointer cell and allocation
freeability in the borrow's reconstruction obligation. -/
theorem type_deref_uniq_own_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (p : Expr) (n size : Nat) (own : Ownership GF) (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedInstruction E L [.hasty p (uniqOwnership κ (ownPtrOwnership n size own))]
      (.read .na1 p) (fun v => [.hasty v.toExpr (uniqOwnership κ own)]) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.type_deref_uniq_own_instr
    E L κ p n size own alive

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow
