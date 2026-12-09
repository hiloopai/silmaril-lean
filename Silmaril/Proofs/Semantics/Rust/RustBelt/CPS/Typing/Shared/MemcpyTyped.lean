module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.Operational (Location)
open Iris Iris.BI Iris.ProgramLogic Iris.Std
open Silmaril.Semantics.Rust.RustBelt.Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem write_box (E : ExternalCtx) (L : LocalCtx) (size : Nat)
    (before after : Ownership GF) (sized : OwnershipHasSize before size)
    (_afterSized : OwnershipHasSize after size) :
    ⊢ typedWrite E L (boxOwnership size before) size after (boxOwnership size after) := by
  iunfold typedWrite
  iintro !> %v %tid %F %qL _ _ _ HL Hbox
  cases v
  case' lit lit => cases lit
  case lit.loc l =>
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨Hcontents, Hfree⟩
    icases Hcontents with ⟨%old, Hcells, Hown⟩
    ihave Hsize : iprop(▷ ⌜old.length = size⌝) $$ [Hown]
    · inext
      iapply sized tid old $$ Hown
    imod Hsize with %len
    imod Hcells with Hcells
    imodintro
    iexists l, old
    isplitl []
    · ipureintro
      exact ⟨len, rfl⟩
    iframe Hcells
    iintro Hnew
    imodintro
    iframe HL
    isimp only [boxOwnership]
    iunfold ownedCells at Hnew
    iframe Hnew Hfree
  all_goals
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟩

-- The size law exposes a persistent pure fact while the value ownership
-- stays spatial and is transferred once, through the write close.
omit [TypeG GF] in
private theorem later_size_and_own {size : Nat} (own : Ownership GF)
    (sized : OwnershipHasSize own size) (tid : NaInvPoolName) (vs : List Value) :
    (▷ own tid vs) ⊢ (▷ ⌜vs.length = size⌝) ∗ (▷ own tid vs) :=
  (and_intro (later_mono (sized tid vs)) .rfl).trans persistent_and_sep_mp

theorem read_own_copy (E : ExternalCtx) (L : LocalCtx) (n size : Nat)
    (own : Ownership GF) (copy : OwnershipCopy own) :
    ⊢ typedRead E L (Borrow.ownPtrOwnership n size own) own (Borrow.ownPtrOwnership n size own) := by
  iunfold typedRead
  iintro !> %v %tid %F %qL _ _ _ Hpool HL Hptr
  cases v
  case' lit lit => cases lit
  case lit.loc l =>
    iunfold Borrow.ownPtrOwnership at Hptr
    icases Hptr with ⟨Hcontents, Hfree⟩
    iunfold ownedCells at Hcontents
    icases Hcontents with ⟨%vs, Hcells, Hown⟩
    letI : Persistent (own tid vs) := copy tid vs
    ihave #Hcopy := Hown
    imod Hcells with Hcells
    imodintro
    iexists l, vs, 1
    iframe Hcells Hcopy
    isplitl []
    · ipureintro
      rfl
    iintro Hcells
    imodintro
    iframe Hpool HL
    isimp only [Borrow.ownPtrOwnership]
    iframe Hfree
    inext
    iunfold ownedCells
    iexists vs
    iframe Hcells Hcopy
  all_goals
    iunfold Borrow.ownPtrOwnership at Hptr
    icases Hptr with ⟨⟩

theorem read_own_move (E : ExternalCtx) (L : LocalCtx) (n size : Nat)
    (own : Ownership GF) (sized : OwnershipHasSize own size) :
    ⊢ typedRead E L (Borrow.ownPtrOwnership n size own) own
      (Borrow.ownPtrOwnership n size (uninitOwnership size)) := by
  iunfold typedRead
  iintro !> %v %tid %F %qL _ _ _ Hpool HL Hptr
  cases v
  case' lit lit => cases lit
  case lit.loc l =>
    iunfold Borrow.ownPtrOwnership at Hptr
    icases Hptr with ⟨Hcontents, Hfree⟩
    iunfold ownedCells at Hcontents
    icases Hcontents with ⟨%vs, Hcells, Hown⟩
    icases later_size_and_own own sized tid vs $$ Hown with ⟨Hsize, Hown⟩
    imod Hcells with Hcells
    imodintro
    iexists l, vs, 1
    iframe Hcells Hown
    isplitl []
    · ipureintro
      rfl
    iintro Hcells
    imodintro
    iframe Hpool HL
    isimp only [Borrow.ownPtrOwnership]
    iframe Hfree
    inext
    iunfold ownedCells
    iexists vs
    iframe Hcells
    iunfold uninitOwnership
    iexact Hsize
  all_goals
    iunfold Borrow.ownPtrOwnership at Hptr
    icases Hptr with ⟨⟩

theorem read_box_move (E : ExternalCtx) (L : LocalCtx) (size : Nat)
    (own : Ownership GF) (sized : OwnershipHasSize own size) :
    ⊢ typedRead E L (boxOwnership size own) own (boxOwnership size (uninitOwnership size)) := by
  simpa only [Borrow.own_ptr_box] using read_own_move E L size size own sized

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
            typeCtxEntry tid (.hasty pSrc srcOut) }} := by
  iunfold typedWrite, typedRead
  iintro #Hwrite #Hread #HLft #HE Hpool HL HDst HSrc
  have bindDst (post : Value → IProp GF) :
      WP pDst @ F {{ v, WP (memcpyExpr v.toExpr (.lit (.int n)) pSrc) @ F {{ post }} }} ⊢
        WP (memcpyExpr pDst (.lit (.int n)) pSrc) @ F {{ post }} :=
    wp_bind (EvContext.fill ([.appR memcpyFn [] [.lit (.int n), pSrc]] : Context))
  iapply bindDst
  iapply wp_hasty F tid pDst dstIn _ $$ HDst
  iintro %vDst %evalDst HDst
  have bindSrc (post : Value → IProp GF) :
      WP pSrc @ F {{ v, WP (memcpyExpr vDst.toExpr (.lit (.int n)) v.toExpr) @ F {{ post }} }} ⊢
        WP (memcpyExpr vDst.toExpr (.lit (.int n)) pSrc) @ F {{ post }} :=
    wp_bind (EvContext.fill ([.appR memcpyFn [vDst, .lit (.int n)] []] : Context))
  iapply bindSrc
  iapply wp_hasty F tid pSrc srcIn _ $$ HSrc
  iintro %vSrc %evalSrc HSrc
  iapply fupd_wp
  have halves := local_ctx_half (GF := GF) qL L
  icases halves.mp $$ HL with ⟨HDstL, HSrcL⟩
  imod Hwrite $$ %vDst %tid %F %qL.half %mask HLft HE HDstL HDst with
    ⟨%dst, %old, %facts, HDstCells, HDstClose⟩
  imod Hread $$ %vSrc %tid %F %qL.half %mask HLft HE Hpool HSrcL HSrc with
    ⟨%src, %vs, %q, %srcAddress, HSrcCells, Hown, HSrcClose⟩
  obtain ⟨dstLen, rfl⟩ := facts
  subst vSrc
  icases later_size_and_own own sized tid vs $$ Hown with ⟨Hsize, Hown⟩
  imod Hsize with %srcLen
  imodintro
  have locExpr (l : Location) : (Value.lit (.loc l)).toExpr = .lit (.loc l) := rfl
  isimp only [locExpr]
  iapply wp_fupd
  have dstSize : (old.length : Int) = n := (congrArg Int.ofNat dstLen).trans sizeEq
  have srcSize : (vs.length : Int) = n := (congrArg Int.ofNat srcLen).trans sizeEq
  ihave Hcopy := wp_memcpy F dst src old vs q n dstSize srcSize $$ [$HDstCells $HSrcCells]
  have notVal : toVal (memcpyExpr (.lit (.loc dst)) (.lit (.int n)) (.lit (.loc src))) = none := rfl
  have age := wp_frame_step_l' (s := .NotStuck) (E₁ := F) (E₂ := F)
    (R := own tid vs)
    (Φ := fun w => iprop(⌜w = .lit .poison⌝ ∗ mapstoVec dst 1 vs ∗ mapstoVec src q vs))
    notVal LawfulSet.subset_refl
  ihave Haged := age $$ [$Hown $Hcopy]
  iapply wp_wand $$ Haged
  iintro %w ⟨Hnew, %poison, HDstCells, HSrcCells⟩
  imod HDstClose $$ [HDstCells Hnew] with ⟨HDstL, HDst⟩
  · inext
    iunfold ownedCells
    iexists vs
    iframe HDstCells Hnew
  imod HSrcClose $$ HSrcCells with ⟨Hpool, HSrcL, HSrc⟩
  imodintro
  ihave HL := halves.mpr $$ [$HDstL $HSrcL]
  iframe %poison Hpool HL
  isplitl [HDst]
  · iapply (tctx_hasty_val' tid pDst (.lit (.loc dst)) dstOut
      evalDst).mpr $$ HDst
  · iapply (tctx_hasty_val' tid pSrc (.lit (.loc src)) srcOut
      evalSrc).mpr $$ HSrc

theorem type_memcpy_instr (E : ExternalCtx) (L : LocalCtx) (size : Nat)
    (own dstIn dstOut srcIn srcOut : Ownership GF) (sized : OwnershipHasSize own size)
    (write : ⊢ typedWrite E L dstIn size own dstOut)
    (read : ⊢ typedRead E L srcIn own srcOut)
    (n : Int) (sizeEq : (size : Int) = n) (pDst pSrc : Expr) :
    ⊢ typedInstruction E L
      [.hasty pDst dstIn, .hasty pSrc srcIn]
      (memcpyExpr pDst (.lit (.int n)) pSrc)
      (fun _ => [.hasty pDst dstOut,
        .hasty pSrc srcOut]) := by
  iunfold typedInstruction
  isimp only [typeCtx]
  iintro %tid #HLft #HE Hpool HL ⟨HDst, HSrc, _⟩
  have mask : (↑lftN ∪ ↑lrustN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  isimp only [← local_ctx_at_one L] at HL
  ihave #Hwrite := write
  ihave #Hread := read
  ihave Hcopy := type_memcpy_iris E L size own dstIn dstOut srcIn srcOut sized tid 1 ⊤ mask
    n sizeEq pDst pSrc $$ Hwrite Hread HLft HE Hpool HL HDst HSrc
  iapply wp_wand $$ Hcopy
  iintro %_ ⟨_, Hpool, HL, HDst, HSrc⟩
  isimp only [local_ctx_at_one L] at HL
  iframe Hpool HL HDst HSrc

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
  type_seq E L C T rest
    [.hasty pDst dstIn, .hasty pSrc srcIn]
    [.hasty pDst dstOut, .hasty pSrc srcOut]
    (memcpyExpr pDst (.lit (.int n)) pSrc) e closed
    (type_memcpy_instr E L size own dstIn dstOut srcIn srcOut sized write read n sizeEq pDst pSrc) extract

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
            typeCtxEntry tid (.hasty pSrc (shrCopyOwnership κ layout.own)) }} := by
  ihave #Hwrite := write_box E L layout.size before layout.own sized layout.own_size
  ihave #Hread := read_shr_copy E L κ layout alive
  iapply type_memcpy_iris E L layout.size layout.own _ _ _ _ layout.own_size
    tid qL F mask n sizeEq pDst pSrc $$ Hwrite Hread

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
            typeCtxEntry tid (.hasty pSrc (shrCopyOwnership κSrc layout.own)) }} := by
  ihave #Hwrite := write_uniq E L κDst layout.size layout.own layout.own_size dstAlive
  ihave #Hread := read_shr_copy E L κSrc layout srcAlive
  iapply type_memcpy_iris E L layout.size layout.own _ _ _ _ layout.own_size
    tid qL F mask n sizeEq pDst pSrc $$ Hwrite Hread

theorem type_memcpy_box_shared_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (layout : FracturedCopyLayout GF) (before : Ownership GF)
    (sized : OwnershipHasSize before layout.size) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (n : Int) (sizeEq : (layout.size : Int) = n) (pDst pSrc : Expr) :
    ⊢ typedInstruction E L
      [.hasty pDst (boxOwnership layout.size before), .hasty pSrc (shrCopyOwnership κ layout.own)]
      (memcpyExpr pDst (.lit (.int n)) pSrc)
      (fun _ => [.hasty pDst (boxOwnership layout.size layout.own),
        .hasty pSrc (shrCopyOwnership κ layout.own)]) :=
  type_memcpy_instr E L layout.size layout.own _ _ _ _ layout.own_size
    (write_box E L layout.size before layout.own sized layout.own_size)
    (read_shr_copy E L κ layout alive) n sizeEq pDst pSrc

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
  type_memcpy_instr E L layout.size layout.own _ _ _ _ layout.own_size
    (write_uniq E L κDst layout.size layout.own layout.own_size dstAlive)
    (read_shr_copy E L κSrc layout srcAlive) n sizeEq pDst pSrc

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
  type_memcpy_extract E L C T rest layout.size layout.own _ _ _ _ layout.own_size
    (write_box E L layout.size before layout.own sized layout.own_size)
    (read_shr_copy E L κ layout alive) n sizeEq pDst pSrc e closed extract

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
  type_memcpy_extract E L C T rest layout.size layout.own _ _ _ _ layout.own_size
    (write_uniq E L κDst layout.size layout.own layout.own_size dstAlive)
    (read_shr_copy E L κSrc layout srcAlive) n sizeEq pDst pSrc e closed extract

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
