module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Owned.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Cell
open Operational (Location)
open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (larger := scope) (by simp)

private theorem fixed_value (v : Value) (name : String) (arg : Expr) :
    v.toExpr.subst name arg = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed (by simp)

attribute [local simp] closed_value_at fixed_value refcellUnitDone refcellBoolDone refcellOwnedClientCall
  deleteExpr Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder Expr.subst Expr.substEach
  Binder.names Binder.name? List.filterMap

private theorem uninit_zero_to_box_unit (tid : NaInvPoolName) (r : Value) :
    boxOwnership 0 (uninitOwnership 0) tid [r] ⊢ packedBox packedUnit tid [r] := by
  cases r
  case' lit literal => cases literal
  case lit.loc l =>
    iintro _
    have box : packedBox (packedUnit (GF := GF)) = boxOwnership 0 unitOwnership := rfl
    isimp only [box]
    iapply (box_unit_ownership tid (.lit (.loc l))).mpr
    iunfold boxUnitOwn
    ipureintro
    exact ⟨l, rfl⟩
  all_goals exact false_elim

private theorem wp_unit_done (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName) (r : Value) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox packedUnit tid [r] -∗
      WP (Expr.app refcellUnitReturn.toExpr [r.toExpr]) {{ v,
        ⌜v = .lit (.int 0)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx L }} := by
  let body := refcellUnitDone (.var "result")
  let post : Value → IProp GF :=
    fun v => iprop(⌜v = .lit (.int 0)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx L)
  have subst : body.substValues [.anon, .named "result"] [refcellUnitReturn, r] =
      some (refcellUnitDone r.toExpr) := by simp [body, Expr.substValues, Expr.substList]
  have beta : (▷ WP (refcellUnitDone r.toExpr) {{ post }}) ⊢
      WP (Expr.app refcellUnitReturn.toExpr [r.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "result"] body refcellUnitReturn.closed [r] subst post
  iintro #HLft #HE Hpool HL Hr
  iapply beta
  inext
  have box : packedBox (packedUnit (GF := GF)) = boxOwnership 0 unitOwnership := rfl
  isimp only [box] at Hr
  iunfold refcellUnitDone
  iapply wp_delete_then E L tid 0 unitOwnership (owned_size packedUnit) r
    (.lit (.int 0)) rfl post $$ HLft HE Hpool HL Hr []
  iintro Hpool HL
  iapply wp_value (show Language.IntoVal (.lit (.int 0) : Expr) (.lit (.int 0)) from ⟨rfl⟩)
  iunfold post
  iframe Hpool HL
  ipureintro
  rfl

private theorem wp_bool_done (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName) (r : Value) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox boolPacked tid [r] -∗
      WP (Expr.app refcellBoolReturn.toExpr [r.toExpr]) {{ v,
        boolOwnership tid [v] ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx L }} := by
  let body := refcellBoolDone (.var "result")
  let post : Value → IProp GF :=
    fun v => iprop(boolOwnership tid [v] ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx L)
  have subst : body.substValues [.anon, .named "result"] [refcellBoolReturn, r] =
      some (refcellBoolDone r.toExpr) := by simp [body, Expr.substValues, Expr.substList]
  have beta : (▷ WP (refcellBoolDone r.toExpr) {{ post }}) ⊢
      WP (Expr.app refcellBoolReturn.toExpr [r.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "result"] body refcellBoolReturn.closed [r] subst post
  iintro #HLft #HE Hpool HL Hr
  iapply beta
  inext
  have box : packedBox (boolPacked (GF := GF)) = boxOwnership 1 boolOwnership := rfl
  isimp only [box] at Hr
  let tail := Expr.letIn .anon (deleteExpr 1 r.toExpr) (.var "flag")
  isimp only [show refcellBoolDone r.toExpr = .letIn (.named "flag") (.read .na1 r.toExpr) tail from rfl]
  iapply wp_load_single_box_then boolOwnership (owned_size boolPacked) tid r "flag" tail
    (by simp [tail]) post $$ Hr [Hpool HL]
  iintro %b Hbool Hr
  have inst : tail.subst "flag" b.toExpr = .letIn .anon (deleteExpr 1 r.toExpr) b.toExpr := by simp [tail]
  isimp only [inst]
  iapply wp_delete_then E L tid 1 (uninitOwnership 1) (uninit_ownership_has_size 1) r
    b.toExpr b.closed post $$ HLft HE Hpool HL Hr [Hbool]
  iintro Hpool HL
  iapply wp_value (show Language.IntoVal b.toExpr b from ⟨rfl⟩)
  iunfold post
  iframe Hbool Hpool HL

variable [ElemG GF (constOF RefCellGhost)]

theorem wp_refcell_unit_client (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      WP refcellUnitClient {{ v, ⌜v = .lit (.int 0)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx L }} := by
  let tail := refcellOwnedClientCall 0 refcellUnitReturn (.var "r")
  let post : Value → IProp GF :=
    fun v => iprop(⌜v = .lit (.int 0)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx L)
  iintro #HLft #HE Hpool HL
  iunfold refcellUnitClient
  iapply wp_new_then E L tid 0 tail (by simp [tail]) post $$ HLft HE Hpool HL []
  iintro %r Hpool HL Hr
  have inst : tail.subst "r" r.toExpr = refcellRoundtrip 0 refcellUnitReturn r := by
    simp [tail, refcellRoundtrip]
  isimp only [inst]
  ihave Hr := uninit_zero_to_box_unit tid r $$ Hr
  isimp only [show refcellRoundtrip 0 refcellUnitReturn r =
    refcellRoundtrip (packedUnit (GF := GF)).size refcellUnitReturn r from rfl]
  iapply wp_refcell_roundtrip E L tid packedUnit refcellUnitReturn r post $$ HLft HE Hpool HL Hr []
  iintro %result Hpool HL Hresult
  iapply wp_unit_done E L tid result $$ HLft HE Hpool HL Hresult

theorem wp_refcell_bool_client (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      WP refcellBoolClient {{ v, boolOwnership tid [v] ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx L }} := by
  let tail := Expr.letIn .anon (.write .na1 (.var "r") (.lit (.int 1)))
    (refcellOwnedClientCall 1 refcellBoolReturn (.var "r"))
  let post : Value → IProp GF :=
    fun v => iprop(boolOwnership tid [v] ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx L)
  iintro #HLft #HE Hpool HL
  iunfold refcellBoolClient
  iapply wp_new_then E L tid 1 tail (by simp [tail]) post $$ HLft HE Hpool HL []
  iintro %r Hpool HL Hr
  let call := refcellRoundtrip 1 refcellBoolReturn r
  let one : Value := .lit (.int 1)
  have inst : tail.subst "r" r.toExpr = .letIn .anon (.write .na1 r.toExpr one.toExpr) call := by
    simp [tail, one, show (Value.lit (.int 1)).toExpr = Expr.lit (.int 1) from rfl, call, refcellRoundtrip]
  isimp only [inst]
  iapply wp_store_single_box_then boolOwnership tid one r call (by simp [call, refcellRoundtrip]) post $$
    Hr [] [Hpool HL]
  · iunfold one, boolOwnership
    ipureintro
    exact Or.inr rfl
  iintro Hr
  have box : packedBox (boolPacked (GF := GF)) = boxOwnership 1 boolOwnership := rfl
  isimp only [← box] at Hr
  isimp only [show call = refcellRoundtrip (boolPacked (GF := GF)).size refcellBoolReturn r from rfl]
  iapply wp_refcell_roundtrip E L tid boolPacked refcellBoolReturn r post $$ HLft HE Hpool HL Hr []
  iintro %result Hpool HL Hresult
  iapply wp_bool_done E L tid result $$ HLft HE Hpool HL Hresult

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
