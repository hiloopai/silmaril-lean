module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Equalization

public section

namespace Silmaril.Semantics.Rust.RustBelt.Lifetime

open Iris Iris.BI Iris.Std

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
variable {hlc : HasLC} [InvGS_gen hlc GF]
local bi (IProp GF)

/-- Frozen [`lft_incl_static`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime.v#L182-187). -/
theorem lft_incl_static (γ : GName) (κ : Lft) :
    ⊢ lft_incl (GF := GF) γ κ static :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.lft_incl_static γ κ

/-- Frozen [`lft_eternalize`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime.v#L198-209).
Consume the given positive token into a lifetime invariant. The resulting
inclusion lends part of the current reserve after reclosing the invariant,
and its death clause uses the live reserve to rule out death. -/
theorem lft_eternalize (γ : GName) (E : CoPset) (q : Qp) (κ : Lft) :
    ⊢ lft_tok (GF := GF) γ q κ ={E}=∗ lft_incl γ static κ :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.lft_eternalize γ E q κ

end Silmaril.Semantics.Rust.RustBelt.Lifetime
