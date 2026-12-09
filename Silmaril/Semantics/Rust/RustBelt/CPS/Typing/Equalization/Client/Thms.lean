module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.EqualizationClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed
open Shared.UniqueRef

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Equalize a registered singleton-parent local lifetime before a jump.
The reverse inclusion transports the actual registered unique reference to
the parent lifetime, at the same value path and with the same type frame. -/
theorem type_jump_equalized_unique (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (frame : TypeCtx GF) (κ parent : Lft) (ty : PackedType GF) (k v : Value)
    (member : (⟨k, L, 1, fun args => .hasty args[0].toExpr (packedUniqueRef parent ty).own :: frame⟩ :
      ContCtxEntry GF) ∈ C) :
    ⊢ typedBody E ((κ, [parent]) :: L) C (.hasty v.toExpr (packedUniqueRef κ ty).own :: frame)
      (.app k.toExpr [v.toExpr]) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_jump_equalized_unique E L C frame κ parent ty k v member

/-- Allocate the fresh constituent in the lifetime registry and equalize
its parent intersection. The reverse inclusion lends a real token for the
distinct intersection and recovers the exact caller fraction on close. -/
theorem equalized_fresh_parent_loan (parent : Lft) (q : Qp) :
    ⊢ lftCtx -∗ lft_tok (GF := GF) G.atomicName q parent ={⊤}=∗
      ∃ a : AtomicLft, ⌜lifetimeWithParents [parent] a ≠ parent⌝ ∗
        lifetimeIncl (lifetimeWithParents [parent] a) parent ∗
        lifetimeIncl parent (lifetimeWithParents [parent] a) ∗
        ∃ p : Qp, lft_tok G.atomicName p (lifetimeWithParents [parent] a) ∗
          (lft_tok G.atomicName p (lifetimeWithParents [parent] a) ={⊤}=∗ lft_tok G.atomicName q parent) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.equalized_fresh_parent_loan parent q

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
