module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.MemcpyTyped

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The shared-source part of frozen
[`type_memcpy_iris`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L244-267)
with full destination points-to supplied directly. Evaluate the source hasty
path, execute the recursive source closure, and close the entire read loan.
The destination receives the copied vector and its ownership. -/
theorem wp_memcpy_from_shared (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (layout : FracturedCopyLayout GF) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (tid : NaInvPoolName) (qL : Qp) (F : CoPset) (mask : ↑lftN ∪ ↑lrustN ⊆ F)
    (p : Expr) (dst : Location) (old : List Value) (lengthEq : old.length = layout.size) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid F -∗ localCtxAt qL L -∗
      typeCtxEntry tid (.hasty p (shrCopyOwnership κ layout.own)) -∗ mapstoVec dst 1 old -∗
        WP (memcpyExpr (.lit (.loc dst)) (.lit (.int layout.size)) p) @ F {{ w,
          ⌜w = .lit .poison⌝ ∗ ownedCells dst layout.own tid ∗
            NonAtomicInvariant.own tid F ∗ localCtxAt qL L ∗
            typeCtxEntry tid (.hasty p (shrCopyOwnership κ layout.own)) }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_memcpy_from_shared E L κ layout alive tid qL F mask
    p dst old lengthEq

/-- Frozen [`write_own`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L221-227)
for a whole-block `box`. Lend the full destination vector and retain
its freeability. The close installs the replacement pointee ownership
at the same layout and returns the local context. -/
theorem write_box (E : ExternalCtx) (L : LocalCtx) (size : Nat)
    (before after : Ownership GF) (sized : OwnershipHasSize before size)
    (afterSized : OwnershipHasSize after size) :
    ⊢ typedWrite E L (boxOwnership size before) size after (boxOwnership size after) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.write_box E L size before after sized afterSized

/-- Frozen [`read_own_copy`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L229-236).
Copy the persistent pointee ownership and close the full vector back into
the same owning pointer, preserving slice freeability. -/
theorem read_own_copy (E : ExternalCtx) (L : LocalCtx) (n size : Nat)
    (own : Ownership GF) (copy : OwnershipCopy own) :
    ⊢ typedRead E L (Borrow.ownPtrOwnership n size own) own (Borrow.ownPtrOwnership n size own) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.read_own_copy E L n size own copy

/-- Frozen [`read_own_move`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L238-246).
Transfer the delayed pointee ownership to the reader. Returning the full
vector rebuilds the source as `uninit` at the same size and freeability. -/
theorem read_own_move (E : ExternalCtx) (L : LocalCtx) (n size : Nat)
    (own : Ownership GF) (sized : OwnershipHasSize own size) :
    ⊢ typedRead E L (Borrow.ownPtrOwnership n size own) own
      (Borrow.ownPtrOwnership n size (uninitOwnership size)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.read_own_move E L n size own sized

/-- The whole-block `box` specialization of `read_own_move`. -/
theorem read_box_move (E : ExternalCtx) (L : LocalCtx) (size : Nat)
    (own : Ownership GF) (sized : OwnershipHasSize own size) :
    ⊢ typedRead E L (boxOwnership size own) own (boxOwnership size (uninitOwnership size)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.read_box_move E L size own sized

/-- The ownership interpretation of frozen
[`type_memcpy_iris`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L244-267).
The logical accessors supply the two points-to vectors and close wands.
The CPS copy preserves their separation, transfers the read ownership to
the write close, and returns the original local fraction and pool at the
caller mask. The pointee size law also applies to spatial ownership. -/
theorem type_memcpy_iris (E : ExternalCtx) (L : LocalCtx) (size : Nat)
    (own dstIn dstOut srcIn srcOut : Ownership GF) (sized : OwnershipHasSize own size)
    (tid : NaInvPoolName) (qL : Qp) (F : CoPset) (mask : ↑lftN ∪ ↑lrustN ⊆ F)
    (n : Int) (sizeEq : (size : Int) = n) (pDst pSrc : Expr) :
    ⊢ typedWrite E L dstIn size own dstOut -∗ typedRead E L srcIn own srcOut -∗
      lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid F -∗ localCtxAt qL L -∗
      typeCtxEntry tid (.hasty pDst dstIn) -∗
      typeCtxEntry tid (.hasty pSrc srcIn) -∗
        WP (memcpyExpr pDst (.lit (.int n)) pSrc) @ F {{ w,
          ⌜w = .lit .poison⌝ ∗ NonAtomicInvariant.own tid F ∗ localCtxAt qL L ∗
            typeCtxEntry tid (.hasty pDst dstOut) ∗
            typeCtxEntry tid (.hasty pSrc srcOut) }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_memcpy_iris E L size own dstIn dstOut srcIn srcOut sized
    tid qL F mask n sizeEq pDst pSrc

/-- Frozen [`type_memcpy_instr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L269-281)
using checked proofs of the two ownership accessors. -/
theorem type_memcpy_instr (E : ExternalCtx) (L : LocalCtx) (size : Nat)
    (own dstIn dstOut srcIn srcOut : Ownership GF) (sized : OwnershipHasSize own size)
    (write : ⊢ typedWrite E L dstIn size own dstOut)
    (read : ⊢ typedRead E L srcIn own srcOut)
    (n : Int) (sizeEq : (size : Int) = n) (pDst pSrc : Expr) :
    ⊢ typedInstruction E L
      [.hasty pDst dstIn, .hasty pSrc srcIn]
      (memcpyExpr pDst (.lit (.int n)) pSrc)
      (fun _ => [.hasty pDst dstOut,
        .hasty pSrc srcOut]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_memcpy_instr E L size own dstIn dstOut srcIn srcOut sized write read n sizeEq pDst pSrc

/-- Frozen [`type_memcpy`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L283-291)
using the two-entry context extraction and the output type of each accessor. -/
theorem type_memcpy_extract (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (size : Nat)
    (own dstIn dstOut srcIn srcOut : Ownership GF) (sized : OwnershipHasSize own size)
    (write : ⊢ typedWrite E L dstIn size own dstOut)
    (read : ⊢ typedRead E L srcIn own srcOut)
    (n : Int) (sizeEq : (size : Int) = n) (pDst pSrc e : Expr) (closed : e.Closed [])
    (extract : TypeCtxExtractCtx E L
      [.hasty pDst dstIn, .hasty pSrc srcIn]
      T rest) :
    typedBody E L C (.hasty pDst dstOut ::
        .hasty pSrc srcOut :: rest) e ⊢
      typedBody E L C T (.letIn .anon (memcpyExpr pDst (.lit (.int n)) pSrc) e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_memcpy_extract E L C T rest size own dstIn dstOut srcIn srcOut sized
    write read n sizeEq pDst pSrc e closed extract

/-- Frozen [`type_memcpy_iris`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L244-267)
with the checked box-write and fractured shared-read accessors. The
destination evaluates first. The separated points-to vectors supply
the source and destination to `wp_memcpy`. Each close returns its own
local-context half, and the original source reference is retained. -/
theorem type_memcpy_iris_box_shared (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (layout : FracturedCopyLayout GF) (before : Ownership GF)
    (sized : OwnershipHasSize before layout.size) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (tid : NaInvPoolName) (qL : Qp) (F : CoPset) (mask : ↑lftN ∪ ↑lrustN ⊆ F)
    (n : Int) (sizeEq : (layout.size : Int) = n) (pDst pSrc : Expr) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid F -∗ localCtxAt qL L -∗
      typeCtxEntry tid (.hasty pDst (boxOwnership layout.size before)) -∗
      typeCtxEntry tid (.hasty pSrc (shrCopyOwnership κ layout.own)) -∗
        WP (memcpyExpr pDst (.lit (.int n)) pSrc) @ F {{ w,
          ⌜w = .lit .poison⌝ ∗ NonAtomicInvariant.own tid F ∗ localCtxAt qL L ∗
            typeCtxEntry tid (.hasty pDst (boxOwnership layout.size layout.own)) ∗
            typeCtxEntry tid (.hasty pSrc (shrCopyOwnership κ layout.own)) }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_memcpy_iris_box_shared E L κ layout before sized alive
    tid qL F mask n sizeEq pDst pSrc

/-- The box and shared Copy instance of frozen
[`type_memcpy_instr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L269-281). -/
theorem type_memcpy_box_shared_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (layout : FracturedCopyLayout GF) (before : Ownership GF)
    (sized : OwnershipHasSize before layout.size) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (n : Int) (sizeEq : (layout.size : Int) = n) (pDst pSrc : Expr) :
    ⊢ typedInstruction E L
      [.hasty pDst (boxOwnership layout.size before), .hasty pSrc (shrCopyOwnership κ layout.own)]
      (memcpyExpr pDst (.lit (.int n)) pSrc)
      (fun _ => [.hasty pDst (boxOwnership layout.size layout.own),
        .hasty pSrc (shrCopyOwnership κ layout.own)]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_memcpy_box_shared_instr E L κ layout before sized alive
    n sizeEq pDst pSrc

/-- The box and shared Copy instance of frozen
[`type_memcpy`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L283-291).
The destination is retyped at its original path. The source and every
residual entry remain available to the body. -/
theorem type_memcpy_box_shared_extract (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (κ : Lft) (layout : FracturedCopyLayout GF) (before : Ownership GF)
    (sized : OwnershipHasSize before layout.size) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (n : Int) (sizeEq : (layout.size : Int) = n) (pDst pSrc e : Expr) (closed : e.Closed [])
    (extract : TypeCtxExtractCtx E L
      [.hasty pDst (boxOwnership layout.size before), .hasty pSrc (shrCopyOwnership κ layout.own)]
      T rest) :
    typedBody E L C (.hasty pDst (boxOwnership layout.size layout.own) ::
        .hasty pSrc (shrCopyOwnership κ layout.own) :: rest) e ⊢
      typedBody E L C T (.letIn .anon (memcpyExpr pDst (.lit (.int n)) pSrc) e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_memcpy_box_shared_extract E L C T rest κ layout before
    sized alive n sizeEq pDst pSrc e closed extract

/-- The borrowed-destination instance of frozen
[`type_memcpy_iris`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L244-267)
using [`write_uniq`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L146-158)
and the fractured shared read accessor. The destination close stores the
copied vector at the same pointee type. Both lifetime loans, both path
entries, and the pool return at the caller mask. -/
theorem type_memcpy_iris_uniq_shared (E : ExternalCtx) (L : LocalCtx) (κDst κSrc : Lft)
    (layout : FracturedCopyLayout GF)
    (dstAlive : LocalLifetimeAlive (GF := GF) E L κDst)
    (srcAlive : LocalLifetimeAlive (GF := GF) E L κSrc)
    (tid : NaInvPoolName) (qL : Qp) (F : CoPset) (mask : ↑lftN ∪ ↑lrustN ⊆ F)
    (n : Int) (sizeEq : (layout.size : Int) = n) (pDst pSrc : Expr) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid F -∗ localCtxAt qL L -∗
      typeCtxEntry tid (.hasty pDst (uniqOwnership κDst layout.own)) -∗
      typeCtxEntry tid (.hasty pSrc (shrCopyOwnership κSrc layout.own)) -∗
        WP (memcpyExpr pDst (.lit (.int n)) pSrc) @ F {{ w,
          ⌜w = .lit .poison⌝ ∗ NonAtomicInvariant.own tid F ∗ localCtxAt qL L ∗
            typeCtxEntry tid (.hasty pDst (uniqOwnership κDst layout.own)) ∗
            typeCtxEntry tid (.hasty pSrc (shrCopyOwnership κSrc layout.own)) }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_memcpy_iris_uniq_shared E L κDst κSrc layout dstAlive srcAlive
    tid qL F mask n sizeEq pDst pSrc

/-- The unique destination and shared source instance of frozen `type_memcpy_instr`. -/
theorem type_memcpy_uniq_shared_instr (E : ExternalCtx) (L : LocalCtx) (κDst κSrc : Lft)
    (layout : FracturedCopyLayout GF)
    (dstAlive : LocalLifetimeAlive (GF := GF) E L κDst)
    (srcAlive : LocalLifetimeAlive (GF := GF) E L κSrc)
    (n : Int) (sizeEq : (layout.size : Int) = n) (pDst pSrc : Expr) :
    ⊢ typedInstruction E L
      [.hasty pDst (uniqOwnership κDst layout.own), .hasty pSrc (shrCopyOwnership κSrc layout.own)]
      (memcpyExpr pDst (.lit (.int n)) pSrc)
      (fun _ => [.hasty pDst (uniqOwnership κDst layout.own),
        .hasty pSrc (shrCopyOwnership κSrc layout.own)]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_memcpy_uniq_shared_instr E L κDst κSrc layout dstAlive srcAlive
    n sizeEq pDst pSrc

/-- The unique destination and shared source instance of frozen `type_memcpy`.
Use ordinary context extraction and retain both references and the residual entries. -/
theorem type_memcpy_uniq_shared_extract (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (κDst κSrc : Lft) (layout : FracturedCopyLayout GF)
    (dstAlive : LocalLifetimeAlive (GF := GF) E L κDst)
    (srcAlive : LocalLifetimeAlive (GF := GF) E L κSrc)
    (n : Int) (sizeEq : (layout.size : Int) = n) (pDst pSrc e : Expr) (closed : e.Closed [])
    (extract : TypeCtxExtractCtx E L
      [.hasty pDst (uniqOwnership κDst layout.own), .hasty pSrc (shrCopyOwnership κSrc layout.own)]
      T rest) :
    typedBody E L C (.hasty pDst (uniqOwnership κDst layout.own) ::
        .hasty pSrc (shrCopyOwnership κSrc layout.own) :: rest) e ⊢
      typedBody E L C T (.letIn .anon (memcpyExpr pDst (.lit (.int n)) pSrc) e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_memcpy_uniq_shared_extract E L C T rest κDst κSrc layout
    dstAlive srcAlive n sizeEq pDst pSrc e closed extract

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
