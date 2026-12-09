module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Fork.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Spawn

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Allocate the child pool separately while retaining the parent's full pool. -/
theorem alloc_child_pool (E : CoPset) (parent : NaInvPoolName) :
    NonAtomicInvariant.own (GF := GF) parent ⊤ ⊢ |={E}=>
      ∃ child : NaInvPoolName, ⌜child ≠ parent⌝ ∗
        NonAtomicInvariant.own parent ⊤ ∗ NonAtomicInvariant.own child ⊤ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.alloc_child_pool E parent

/-- The ownership projection of frozen `own_send` (`own.v:131–137`) at
`box`. Change the stored value's thread index under its later while
preserving the cell vector and freeability. -/
theorem box_ownership_send (size : Nat) (own : Ownership GF)
    (send : ∀ sender receiver vs, own sender vs ⊢ own receiver vs)
    (sender receiver : NaInvPoolName) (vs : List Value) :
    boxOwnership size own sender vs ⊢ boxOwnership size own receiver vs :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.box_ownership_send size own send sender receiver vs

/-- Transfer an interpreted Send context to one separately initialized
fork child. The parent keeps its full pool, local lifetimes and residual
entries. The child starts with empty local and continuation contexts. -/
theorem type_fork_ctx_instr (E : ExternalCtx) (L : LocalCtx) (input rest : TypeCtx GF)
    (child : Expr) (send : ∀ sender receiver, typeCtx sender input ⊢ typeCtx receiver input)
    (typed : ⊢ typedBody E [] [] input child) :
    ⊢ typedInstruction E L (input ++ rest) (.fork child) (fun _ => rest) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_fork_ctx_instr E L input rest child send typed

/-- The child-entry seam of `spawn_type` (`typing/lib/spawn.v:95–109`).
Move one Send-owned value to a separately initialized fork child. The
child starts with empty local and continuation contexts. The parent gets
its original pool, local lifetimes, and residual type context. -/
theorem type_fork_instr (E : ExternalCtx) (L : LocalCtx) (rest : TypeCtx GF)
    (arg : Value) (own : Ownership GF) (child : Expr)
    (send : ∀ sender receiver vs, own sender vs ⊢ own receiver vs)
    (typed : ⊢ typedBody E [] [] [.hasty arg.toExpr own] child) :
    ⊢ typedInstruction E L (.hasty arg.toExpr own :: rest) (.fork child) (fun _ => rest) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_fork_instr E L rest arg own child send typed

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
