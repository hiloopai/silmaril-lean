module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Acquire
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.AcquireClient
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Drop.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Cell Shared UniqueRef
open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

omit [ElemG GF (constOF RefCellGhost)] in
private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (larger := scope) (by simp)

omit [ElemG GF (constOF RefCellGhost)] in
private theorem fixed_value (v : Value) (name : String) (arg : Expr) :
    v.toExpr.subst name arg = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed (by simp)

attribute [local simp] closed_value_at fixed_value guardDerefDrop guardDerefEnd
  guardDerefResult guardDerefJump guardDerefBox optionCaseGuard optionSomeGuard optionCopyGuard
  optionWithGuard optionGuardCall optionDropNone deleteExpr newExpr memcpyExpr sumPayloadPath
  newLifetimeExpr endLifetimeExpr Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed
  Expr.substBinder Expr.subst Expr.substEach Binder.names Binder.name? List.filterMap

private theorem wp_guard_end_drop (α β : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (g : Location) (r : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [β]), (β, [])] -∗
      packedBox (packedUniqueRef α ty) tid [r] -∗ ▷ freeable g 1 2 -∗
      (lft_dead G.atomicName α ={⊤}=∗ ▷ ownedCells g (refmutType β ty).own tid) -∗
      WP (guardDerefResult (.lit (.loc g)) r.toExpr) {{ guardDerefPost β tid }} := by
  let L : LocalCtx := [(α, [β]), (β, [])]
  let gv : Value := .lit (.loc g)
  let tail := guardDerefEnd gv.toExpr
  let drop := guardDerefDrop gv.toExpr
  let post := guardDerefPost (GF := GF) β tid
  have closed : tail.Closed [] := by simp [tail]
  have dropClosed : drop.Closed [] := by simp [drop]
  iintro #HLft Hpool HL Hr Hfree Hback
  ihave #HE : externalCtx (GF := GF) [] $$ []
  · iunfold externalCtx
    itrivial
  isimp only [show guardDerefResult (.lit (.loc g)) r.toExpr = .letIn .anon (deleteExpr 1 r.toExpr) tail from rfl]
  isimp only [show packedBox (packedUniqueRef α ty) = boxOwnership 1 (packedUniqueRef α ty).own from rfl] at Hr
  iapply wp_delete_then [] L tid 1 (packedUniqueRef α ty).own (owned_size (packedUniqueRef α ty))
    r tail closed post $$ HLft HE Hpool HL Hr [Hfree Hback]
  iintro Hpool HL
  isimp only [show localCtx (GF := GF) L = iprop(localLifetime α [β] ∗ localCtx [(β, [])]) from rfl] at HL
  icases HL with ⟨Hlocal, HL⟩
  iunfold localLifetime at Hlocal
  icases Hlocal with ⟨%fresh, %shape, Htok, #Hend⟩
  isimp only [show tail = .letIn .anon endLifetimeExpr drop from rfl]
  let next := Value.recursive .anon [.anon] drop dropClosed
  have bind : WP endLifetimeExpr {{ w, WP (Expr.app next.toExpr [w.toExpr]) {{ post }} }} ⊢
      WP (Expr.letIn .anon endLifetimeExpr drop) {{ post }} :=
    wp_bind (EvContext.fill ([.appR next [] []] : CPS.Context))
  ihave Hdeath : (|={⊤}[∅]▷=> lft_dead G.atomicName fresh) $$ [Htok]
  · iapply step_fupd_mask_mono LawfulSet.subset_refl CoPset.subseteq_top
    iapply Hend $$ Htok
  iapply bind
  iapply wp_step_fupd (E₁ := ⊤) (E₂ := ∅) (e := endLifetimeExpr) rfl LawfulSet.empty_subset $$ Hdeath
  iapply wp_end_lifetime
  inext
  iintro Hdead
  ihave HdeadScope : lft_dead G.atomicName α $$ [Hdead]
  · rw [shape]
    iapply (lft_dead_or G.atomicName ([β].foldr lft_intersect static) fresh).mp
    iright
    iexact Hdead
  imod Hback $$ HdeadScope with Hguard
  imodintro
  isimp only [next]
  iapply wp_rec_one .anon .anon drop dropClosed (.lit .poison)
  inext
  isimp only [show unaryBody .anon .anon drop (.lit .poison) = drop from rfl]
  isimp only [drop, guardDerefDrop]
  iapply wp_refmut_drop_call β ty tid optionDropDone gv post $$ HLft Hpool HL [Hguard Hfree] []
  · isimp only [gv, packedBox, show (refmutType β ty).size = 2 from rfl, boxOwnership]
    iunfold ownedCells at Hguard
    isplitr [Hfree]
    · iapply later_intro $$ Hguard
    · iapply later_intro $$ Hfree
  iintro %u Hpool HL _
  have done : (▷ WP (Expr.lit (.int 1)) {{ post }}) ⊢
      WP (Expr.app optionDropDone.toExpr [u.toExpr]) {{ post }} :=
    wp_rec_values .anon [.anon] (.lit (.int 1)) rfl [u] rfl post
  iapply done
  inext
  iapply wp_value (show Language.IntoVal (.lit (.int 1) : Expr) (.lit (.int 1)) from ⟨rfl⟩)
  iunfold post, guardDerefPost
  iframe Hpool HL
  ipureintro
  exact Or.inr rfl

theorem wp_refmut_deref_end_drop (β : Lft) (ty : PackedType GF)
    (tid : NaInvPoolName) (g : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (refmutType β ty) tid [g] -∗
      WP (Expr.app guardDerefHandler.toExpr [g.toExpr]) {{ guardDerefPost β tid }} := by
  let body := Expr.letIn .anon newLifetimeExpr (guardDerefBox (.var "guard"))
  let post := guardDerefPost (GF := GF) β tid
  have subst : body.substValues [.anon, .named "guard"] [guardDerefHandler, g] =
      some (.letIn .anon newLifetimeExpr (guardDerefBox g.toExpr)) := by
    simp [body, Expr.substValues, Expr.substList]
  have beta : (▷ WP (Expr.letIn .anon newLifetimeExpr (guardDerefBox g.toExpr)) {{ post }}) ⊢
      WP (Expr.app guardDerefHandler.toExpr [g.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "guard"] body guardDerefHandler.closed [g] subst post
  iintro #HLft Hpool HL Hguard
  iapply beta
  inext
  cases g
  case' lit literal => cases literal
  case lit.loc g =>
    let gv : Value := .lit (.loc g)
    let markerTail := guardDerefBox gv.toExpr
    have markerClosed : markerTail.Closed [] := by simp [markerTail]
    iapply fupd_wp
    ihave #Hregistry := HLft
    iunfold lftCtx at Hregistry
    imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ CoPset.subseteq_top $$
      Hregistry with ⟨%a, Htok, #Hend⟩
    let fresh : Lft := {a}
    let parent := [β].foldr lft_intersect static
    let α := lft_intersect parent fresh
    let L : LocalCtx := [(α, [β]), (β, [])]
    isimp only [packedBox, show (refmutType β ty).size = 2 from rfl, boxOwnership] at Hguard
    icases Hguard with ⟨Hcells, Hfree⟩
    ihave Hcells : (▷ ownedCells g (refmutType β ty).own tid) $$ [Hcells]
    · iunfold ownedCells
      iexact Hcells
    imod bor_create G.atomicName G.intersectionName α (ownedCells g (refmutType β ty).own tid)
      ⊤ CoPset.subseteq_top $$ Hregistry Hcells with ⟨Hborrow, Hback⟩
    ihave #HE : externalCtx (GF := GF) [] $$ []
    · iunfold externalCtx
      itrivial
    ihave HL : localCtx L $$ [HL Htok]
    · isimp only [show localCtx (GF := GF) L = iprop(localLifetime α [β] ∗ localCtx [(β, [])]) from rfl]
      isplitr [HL]
      · iunfold localLifetime
        iexists fresh
        iframe Htok Hend
        ipureintro
        rfl
      · iexact HL
    have parentAlive : LocalLifetimeAlive (GF := GF) [] L β :=
      lctx_lft_alive_local [] L β [] (by simp [L]) (by simp)
    have alive : LocalLifetimeAlive (GF := GF) [] L α :=
      lctx_lft_alive_local [] L α [β] (by simp [L]) (by
        intro b mem
        have eq : b = β := List.mem_singleton.mp mem
        subst b
        exact parentAlive)
    ihave #Hincl := lft_intersect_incl_l G.atomicName parent fresh
    have parentIncl : ⊢ lft_incl (GF := GF) G.atomicName parent β :=
      lft_intersect_incl_l G.atomicName β static
    ihave #Hparent := parentIncl
    ihave #Hincl := lft_incl_trans G.atomicName α parent β $$ Hincl Hparent
    imodintro
    isimp only [show Expr.letIn .anon newLifetimeExpr (guardDerefBox (Value.lit (.loc g)).toExpr) =
      Expr.app (Value.recursive .anon [.anon] markerTail markerClosed).toExpr
        [(Value.lit .poison).toExpr] from rfl]
    iapply wp_rec_one .anon .anon markerTail markerClosed (.lit .poison)
    inext
    isimp only [show unaryBody .anon .anon markerTail (.lit .poison) = markerTail from rfl]
    let tail := Expr.letIn .anon (.write .na1 (.var "r") gv.toExpr) (guardDerefJump gv.toExpr (.var "r"))
    have closed : tail.Closed ["r"] := by simp [tail]
    isimp only [show markerTail = .letIn (.named "r") (newExpr 1) tail from rfl]
    iapply wp_new_then [] L tid 1 tail closed post $$ HLft HE Hpool HL [Hborrow Hback Hfree]
    iintro %r Hpool HL Hr
    let retBody := guardDerefResult gv.toExpr (.var "result")
    have retClosed : retBody.Closed (Binder.names [.anon, .named "result"]) := by simp [retBody]
    let ret := Value.recursive .anon [.named "result"] retBody retClosed
    let jump := Expr.app refmutDerefMut.toExpr [ret.toExpr, r.toExpr]
    have inst : tail.subst "r" r.toExpr = .letIn .anon (.write .na1 r.toExpr gv.toExpr) jump := by
      have retExpr : ret.toExpr = Expr.recursive .anon [.named "result"] retBody := rfl
      simp [tail, jump, retExpr, retBody]
    isimp only [inst]
    have jumpClosed : jump.Closed [] := by simp [jump]
    have refOwn : (packedUniqueRef α (refmutType β ty)).own tid [gv] =
        bor G.atomicName G.intersectionName α (ownedCells g (refmutType β ty).own tid) := rfl
    isimp only [← refOwn] at Hborrow
    iapply wp_store_single_box_then (packedUniqueRef α (refmutType β ty)).own tid gv r jump
      jumpClosed post $$ Hr Hborrow [Hpool HL Hback Hfree]
    iintro Harg
    isimp only [jump]
    have refBox : packedBox (packedUniqueRef α (refmutType β ty)) =
        boxOwnership 1 (packedUniqueRef α (refmutType β ty)).own := rfl
    isimp only [← refBox] at Harg
    iapply wp_refmut_derefmut_call [] L α β ty alive tid ret r post $$
      HLft HE Hincl Hpool HL Harg [Hback Hfree]
    iintro %result Hpool HL Hresult
    have resultSubst : retBody.substValues [.anon, .named "result"] [ret, result] =
        some (guardDerefResult gv.toExpr result.toExpr) := by
      simp [retBody, Expr.substValues, Expr.substList]
    have resultBeta : (▷ WP (guardDerefResult gv.toExpr result.toExpr) {{ post }}) ⊢
        WP (Expr.app ret.toExpr [result.toExpr]) {{ post }} :=
      wp_rec_values .anon [.named "result"] retBody retClosed [result] resultSubst post
    iapply resultBeta
    inext
    isimp only [show gv.toExpr = Expr.lit (.loc g) from rfl, post]
    iapply wp_guard_end_drop α β ty tid g result $$ HLft Hpool HL Hresult Hfree Hback
  all_goals
    isimp only [packedBox, boxOwnership] at Hguard
    icases Hguard with ⟨⟩

theorem wp_refcell_acquire_deref_end_drop (β : Lft) (ty : PackedType GF)
    (tid : NaInvPoolName) (x : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (sharedRef β (refcellType ty)) tid [x] -∗
      WP (refcellAcquireDerefEndDrop x) {{ _v, ⌜True⌝ }} := by
  iintro #HLft Hpool HL Hbox
  iunfold refcellAcquireDerefEndDrop
  iapply wp_refcell_acquire_call β ty tid guardDerefOption x $$ HLft Hpool HL Hbox []
  iintro %r Hpool HL Hbox
  let body := optionCaseGuard (some guardDerefHandler) (.var "option")
  let post := guardDerefPost (GF := GF) β tid
  have subst : body.substValues [.anon, .named "option"] [guardDerefOption, r] =
      some (optionCaseGuard (some guardDerefHandler) r.toExpr) := by
    simp [body, Expr.substValues, Expr.substList]
  have inspect : (▷ WP (optionCaseGuard (some guardDerefHandler) r.toExpr) {{ post }}) ⊢
      WP (Expr.app guardDerefOption.toExpr [r.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "option"] body guardDerefOption.closed [r] subst post
  have forget : WP (Expr.app guardDerefOption.toExpr [r.toExpr]) {{ post }} ⊢
      WP (Expr.app guardDerefOption.toExpr [r.toExpr]) {{ _v, ⌜True⌝ }} := by
    iintro H
    iapply wp_wand $$ H
    iintro %_ _
    itrivial
  iapply forget
  iapply inspect
  inext
  iapply wp_option_case_guard β ty tid r (some guardDerefHandler) post $$ HLft Hpool HL Hbox [] []
  · iintro Hpool HL
    iunfold post, guardDerefPost
    iframe Hpool HL
    ipureintro
    exact Or.inl rfl
  iintro %g Hpool HL Hguard
  iunfold optionGuardCall
  iapply wp_refmut_deref_end_drop β ty tid g $$ HLft Hpool HL Hguard

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
