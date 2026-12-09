module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Owned

/-!
The owned allocation and deletion rules of frozen
[`own.v:248–304`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L248-304)
(SHA-256 `8b25181dc0468f5c78040dac92f1c3396d6b98fe47135aeef5fdaa0124f803be`).
The source's `own_ptr n ty` is used at `n = ty_size ty`, the `box ty` case.
The hasty path and exact context split follow
[`type_context.v:25–106,227–248`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L25-106)
and the sequencing interface follows
[`programs.v:111–147`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L111-147).
The generic delete rule needs only the contents-length law. The source's `ty_shr`,
`ty_share`, lifetime monotonicity of sharing, and sharing-based subtyping and
borrow rules are outside this ownership interface.
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI

variable {GF : BundledGFunctors}
local bi (IProp GF)

theorem uninit_ownership_has_size (size : Nat) :
    OwnershipHasSize (uninitOwnership (GF := GF) size) size :=
  fun _ _ => .rfl

/-- The ownership instance of frozen zero-width uninitialized-unit equivalence. -/
theorem uninit_ownership_zero : uninitOwnership (GF := GF) 0 = unitOwnership := by
  funext tid vs
  simp only [uninitOwnership, unitOwnership, List.length_eq_zero_iff]

/-- `type_new_instr` with the source's nonnegative signed size, including zero.
The sole result entry is a hasty path owning a box of uninitialized contents. -/
theorem type_new_instr [TypeG GF] (E : ExternalCtx) (L : LocalCtx) (n : Int)
    (nonnegative : 0 ≤ n) :
    ⊢ typedInstruction (GF := GF) E L [] (newExpr n)
      (fun v => [.hasty v.toExpr (boxOwnership n.toNat (uninitOwnership n.toNat))]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_new_instr E L n nonnegative

/-- `type_new` binds the result of allocation. The continuation premise receives
the substituted body with the new box in front of the original type context. -/
theorem type_new [TypeG GF] (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (x : Binder) (n : Int) (e : Expr)
    (closed : e.Closed (Binder.names [x])) (nonnegative : 0 ≤ n) :
    (∀ v : Value, typedBody E L C
      (.hasty v.toExpr (boxOwnership n.toNat (uninitOwnership n.toNat)) :: T)
      (Expr.substBinder x v.toExpr e)) ⊢
    typedBody E L C T (Expr.letIn x (newExpr n) e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_new E L C T x n e closed nonnegative

/-- `type_delete_instr` evaluates the hasty path and consumes its full box.
The result type context is empty for every return value. -/
theorem type_delete_instr [TypeG GF] (E : ExternalCtx) (L : LocalCtx)
    (size : Nat) (own : Ownership GF) (sized : OwnershipHasSize own size) (p : Expr) :
    ⊢ typedInstruction E L [.hasty p (boxOwnership size own)] (deleteExpr (size : Int) p)
      (fun _ => []) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_delete_instr E L size own sized p

/-- `type_delete` for exact extraction of one hasty box entry. The tail body
receives the residual type context with the same lifetime and continuation contexts.
The permutation specializes source extraction to moving the selected entry to the front.
No context entry is duplicated or weakened by this extraction. -/
theorem type_delete [TypeG GF] (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (size : Nat) (own : Ownership GF) (sized : OwnershipHasSize own size)
    (p e : Expr) (closed : e.Closed [])
    (extract : T.Perm (.hasty p (boxOwnership size own) :: rest)) :
    typedBody E L C rest e ⊢
      typedBody E L C T (Expr.letIn .anon (deleteExpr (size : Int) p) e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_delete E L C T rest size own sized p e closed extract

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
