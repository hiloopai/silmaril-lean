module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Map.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.AcquireClient
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefDrop
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMap
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Acquire.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Map.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Cell Shared
open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (larger := scope) (by simp)

private theorem fixed_value (v : Value) (name : String) (arg : Expr) :
    v.toExpr.subst name arg = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed (by simp)

attribute [local simp] closed_value_at fixed_value refMapProjectBody refMapDropAfterRead refMapCleanup
  refMapDropMapped refMapDerefMapped refMapBorrowMapped refMapProjectGuard
  optionCaseGuard optionSomeGuard optionCopyGuard optionWithGuard optionGuardCall optionDropNone
  deleteExpr newExpr memcpyExpr sumPayloadPath productOffsetPath newLifetimeExpr endLifetimeExpr
  Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder Expr.subst Expr.substEach
  Binder.names Binder.name? List.filterMap

private theorem wp_project_second (E : ExternalCtx) (L : LocalCtx) (α : Lft) (tid : NaInvPoolName)
    (k e x : Value) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox packedUnit tid [e] -∗ packedBox (sharedRef α refMapBoolPair) tid [x] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (sharedRef α boolPacked) tid [x] -∗
        WP (Expr.app k.toExpr [x.toExpr]) {{ _v, True }}) -∗
      WP (refMapProjectBody k.toExpr e.toExpr x.toExpr) {{ _v, True }} := by
  let src := sharedRef α (refMapBoolPair (GF := GF))
  let dst := sharedRef α (boolPacked (GF := GF))
  let jump := Expr.app k.toExpr [x.toExpr]
  let write := Expr.letIn .anon (.write .na1 x.toExpr (.var "field")) jump
  let offset := Expr.letIn (.named "field") (productOffsetPath (.var "base") 1) write
  let after := Expr.letIn (.named "base") (.read .na1 x.toExpr) offset
  let post : Value → IProp GF := fun _ => iprop(True)
  iintro #HLft #HE Hpool HL He Hx Hnext
  isimp only [show packedBox (packedUnit (GF := GF)) = boxOwnership 0 unitOwnership from rfl] at He
  isimp only [show refMapProjectBody k.toExpr e.toExpr x.toExpr =
    Expr.letIn .anon (deleteExpr 0 e.toExpr) after from rfl]
  iapply wp_delete_then E L tid 0 unitOwnership (owned_size packedUnit) e after
    (by simp [after, offset, write, jump]) post $$ HLft HE Hpool HL He [Hx Hnext]
  iintro Hpool HL
  isimp only [after]
  isimp only [show packedBox (sharedRef α refMapBoolPair) = boxOwnership 1 src.own from rfl] at Hx
  iapply wp_load_single_box_then src.own (owned_size src) tid x "base" offset
    (by simp [offset, write, jump]) post $$ Hx [Hpool HL Hnext]
  iintro %v Hshared Hspent
  isimp only [show src.own tid [v] = shrOwnership (refMapBoolPair.shared α) tid [v] from rfl] at Hshared
  cases v
  case' lit literal => cases literal
  case lit.loc base =>
    let field : Value := .lit (.loc (base.shift 1))
    let p := productOffsetPath (.lit (.loc base)) 1
    have ifield : evalPath p = some field := rfl
    have inst : offset.subst "base" (Value.lit (.loc base)).toExpr =
        .letIn (.named "field") p write := by
      simp [offset, p, write, jump, show (Value.lit (.loc base)).toExpr = Expr.lit (.loc base) from rfl]
    isimp only [inst]
    have fieldView : shrOwnership ((refMapBoolPair (GF := GF)).shared α) tid [.lit (.loc base)] =
        iprop(boolPacked.shared α tid base ∗ dst.own tid [field]) := rfl
    isimp only [fieldView] at Hshared
    icases Hshared with ⟨_, Hfield⟩
    iapply wp_spawn_let (.named "field") p write (by simp [write, jump])
    ihave Hpath := wp_eval_path (GF := GF) ⊤ p field ifield
    iapply wp_wand $$ Hpath
    iintro %w %same
    subst w
    inext
    have addr : Expr.substBinder (.named "field") field.toExpr write =
        .letIn .anon (.write .na1 x.toExpr field.toExpr) jump := by simp [write, jump]
    isimp only [addr]
    iapply wp_store_single_box_then dst.own tid field x jump (by simp [jump]) post $$
      Hspent Hfield [Hpool HL Hnext]
    iintro Hresult
    isimp only [jump]
    iapply Hnext $$ Hpool HL [Hresult]
    isimp only [show packedBox (sharedRef α boolPacked) = boxOwnership 1 dst.own from rfl]
    iexact Hresult
  all_goals
    iunfold shrOwnership at Hshared
    icases Hshared with ⟨⟩

theorem ref_map_project_second_type :
    TypedVal (GF := GF) refMapProjectSecond
      (functionOwnership (refMapCallbackParams refMapBoolPair boolPacked packedUnit ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩)) := by
  let fp := refMapCallbackParams (refMapBoolPair (GF := GF)) boolPacked packedUnit ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩
  have subst (k e x : Value) :
      (refMapProjectBody (.var "return") (.var "env") (.var "arg")).substValues
        [.anon, .named "return", .named "env", .named "arg"] [refMapProjectSecond, k, e, x] =
        some (refMapProjectBody k.toExpr e.toExpr x.toExpr) := by simp [Expr.substValues, Expr.substList]
  apply typed_binary_value fp (.named "env") (.named "arg") _ refMapProjectSecond.closed
    (fun k e x => refMapProjectBody k.toExpr e.toExpr x.toExpr) subst
  intro α call tid k e x
  change ⊢ lftCtx -∗ externalCtx ((fp α).external call) -∗ NonAtomicInvariant.own tid ⊤ -∗
    localCtx [(call, [])] -∗ packedBox packedUnit tid [e] -∗ packedBox (sharedRef α refMapBoolPair) tid [x] -∗
    (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
      packedBox (sharedRef α boolPacked) tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ _v, True }}) -∗
    WP (refMapProjectBody k.toExpr e.toExpr x.toExpr) {{ _v, True }}
  iintro #HLft #HE Hpool HL He Hx Hnext
  iapply wp_project_second ((fp α).external call) [(call, [])] α tid k e x $$
    HLft HE Hpool HL He Hx [Hnext]
  iintro Hpool HL Hresult
  iapply Hnext $$ %x Hpool HL Hresult


private noncomputable def mapPost (β : Lft) (tid : NaInvPoolName) (v : Value) : IProp GF :=
  iprop(⌜v = .lit (.int 1)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx [(β, [])])

variable [ElemG GF (constOF RefCellGhost)]

private theorem wp_cleanup_mapped (α β : Lft) (tid : NaInvPoolName) (guard : Location) (r : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [β]), (β, [])] -∗
      boxOwnership 1 (uninitOwnership 1) tid [r] -∗ ▷ freeable guard 1 2 -∗
      (lft_dead G.atomicName α ={⊤}=∗ ▷ ownedCells guard (refType β boolPacked).own tid) -∗
      WP (refMapCleanup (.lit (.loc guard)) r.toExpr) {{ mapPost β tid }} := by
  let L : LocalCtx := [(α, [β]), (β, [])]
  let gv : Value := .lit (.loc guard)
  let tail := Expr.letIn .anon endLifetimeExpr (refMapDropMapped gv.toExpr)
  let drop := refMapDropMapped gv.toExpr
  let post := mapPost (GF := GF) β tid
  have tailClosed : tail.Closed [] := by simp [tail]
  have dropClosed : drop.Closed [] := by simp [drop]
  iintro #HLft Hpool HL Hr Hfree Hback
  ihave #HE : externalCtx (GF := GF) [] $$ []
  · iunfold externalCtx
    itrivial
  isimp only [show refMapCleanup (.lit (.loc guard)) r.toExpr =
    .letIn .anon (deleteExpr 1 r.toExpr) tail from rfl]
  iapply wp_delete_then [] L tid 1 (uninitOwnership 1) (uninit_ownership_has_size 1) r tail tailClosed post $$
    HLft HE Hpool HL Hr [Hfree Hback]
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
  isimp only [drop, refMapDropMapped]
  iapply wp_ref_drop_call β boolPacked tid optionDropDone gv post $$ HLft Hpool HL [Hguard Hfree] []
  · isimp only [gv, packedBox, show (refType β (boolPacked (GF := GF))).size = 2 from rfl, boxOwnership]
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
  iunfold post, mapPost
  iframe Hpool HL
  ipureintro
  rfl

private theorem wp_drop_after_read (α β : Lft) (tid : NaInvPoolName) (guard : Location) (r : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [β]), (β, [])] -∗
      packedBox (sharedRef α boolPacked) tid [r] -∗ ▷ freeable guard 1 2 -∗
      (lft_dead G.atomicName α ={⊤}=∗ ▷ ownedCells guard (refType β boolPacked).own tid) -∗
      WP (refMapDropAfterRead (.lit (.loc guard)) r.toExpr) {{ mapPost β tid }} := by
  let L : LocalCtx := [(α, [β]), (β, [])]
  let own := shrCopyOwnership (GF := GF) α boolLayout.own
  let cleanup := refMapCleanup (.lit (.loc guard)) r.toExpr
  let after := Expr.letIn .anon (.read .na1 (.var "ptr")) cleanup
  let post := mapPost (GF := GF) β tid
  have aliveB : LocalLifetimeAlive (GF := GF) [] L β :=
    lctx_lft_alive_local [] L β [] (by simp [L]) (by simp)
  have aliveA : LocalLifetimeAlive (GF := GF) [] L α :=
    lctx_lft_alive_local [] L α [β] (by simp [L]) (by
      intro b mem
      have eq : b = β := List.mem_singleton.mp mem
      subst b
      exact aliveB)
  iintro #HLft Hpool HL Hr Hfree Hback
  isimp only [show packedBox (sharedRef α boolPacked) = boxOwnership 1 own from rfl] at Hr
  isimp only [show refMapDropAfterRead (.lit (.loc guard)) r.toExpr =
    .letIn (.named "ptr") (.read .na1 r.toExpr) after from rfl]
  iapply wp_load_single_box_then own (owned_size (sharedRef α boolPacked)) tid r "ptr" after
    (by simp [after, cleanup]) post $$ Hr [Hpool HL Hfree Hback]
  iintro %p Href Hr
  have inst : after.subst "ptr" p.toExpr = .letIn .anon (.read .na1 p.toExpr) cleanup := by simp [after, cleanup]
  isimp only [inst]
  iapply wp_spawn_let .anon _ cleanup (by simp [cleanup])
  ihave Hread := type_deref_shr_copy_path_instr [] L α boolLayout rfl aliveA p.toExpr
  iunfold typedInstruction at Hread
  ihave Hread := Hread $$ %tid HLft [] Hpool HL [Href]
  · iunfold externalCtx
    itrivial
  · iapply (type_ctx_value tid p own).mpr $$ Href
  iapply wp_wand $$ Hread
  iintro %_ ⟨Hpool, HL, _⟩
  inext
  iunfold Expr.substBinder
  isimp only [cleanup, post]
  iapply wp_cleanup_mapped α β tid guard r $$ HLft Hpool HL Hr Hfree Hback

theorem wp_ref_map_deref_drop (β : Lft) (tid : NaInvPoolName) (guard : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (refType β boolPacked) tid [guard] -∗
      WP (Expr.app refMapMappedCont.toExpr [guard.toExpr])
        {{ v, ⌜v = .lit (.int 1)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx [(β, [])] }} := by
  let body := refMapBorrowMapped (.var "mapped")
  let post := mapPost (GF := GF) β tid
  have subst : body.substValues [.anon, .named "mapped"] [refMapMappedCont, guard] =
      some (refMapBorrowMapped guard.toExpr) := by simp [body, Expr.substValues, Expr.substList]
  have beta : (▷ WP (refMapBorrowMapped guard.toExpr) {{ post }}) ⊢
      WP (Expr.app refMapMappedCont.toExpr [guard.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "mapped"] body refMapMappedCont.closed [guard] subst post
  change ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
    packedBox (refType β boolPacked) tid [guard] -∗ WP (Expr.app refMapMappedCont.toExpr [guard.toExpr]) {{ post }}
  iintro #HLft Hpool HL Hguard
  iapply beta
  inext
  cases guard
  case' lit literal => cases literal
  case lit.loc orig =>
    let gv : Value := .lit (.loc orig)
    let ty := boolPacked (GF := GF)
    let after := Expr.letIn .anon (.write .na1 (.var "r") gv.toExpr) (refMapDerefMapped gv.toExpr (.var "r"))
    let markerTail := Expr.letIn (.named "r") (newExpr 1) after
    have markerClosed : markerTail.Closed [] := by simp [markerTail, after]
    iapply fupd_wp
    ihave #Hregistry := HLft
    iunfold lftCtx at Hregistry
    imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ CoPset.subseteq_top $$
      Hregistry with ⟨%a, Htok, #Hend⟩
    let fresh : Lft := {a}
    let parent := [β].foldr lft_intersect static
    let α := lft_intersect parent fresh
    let L : LocalCtx := [(α, [β]), (β, [])]
    isimp only [packedBox, show (refType β (boolPacked (GF := GF))).size = 2 from rfl, boxOwnership] at Hguard
    icases Hguard with ⟨Hcells, Hfree⟩
    ihave Hcells : (▷ ownedCells orig (refType β ty).own tid) $$ [Hcells]
    · iunfold ownedCells
      iexact Hcells
    imod bor_create G.atomicName G.intersectionName α (ownedCells orig (refType β ty).own tid)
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
    have aliveB : LocalLifetimeAlive (GF := GF) [] L β :=
      lctx_lft_alive_local [] L β [] (by simp [L]) (by simp)
    have aliveA : LocalLifetimeAlive (GF := GF) [] L α :=
      lctx_lft_alive_local [] L α [β] (by simp [L]) (by
        intro b mem
        have eq : b = β := List.mem_singleton.mp mem
        subst b
        exact aliveB)
    have parentIncl : ⊢ lft_incl (GF := GF) G.atomicName parent β := lft_intersect_incl_l G.atomicName β static
    ihave #Hparent := parentIncl
    ihave #Hincl := lft_intersect_incl_l G.atomicName parent fresh
    ihave #Hincl := lft_incl_trans G.atomicName α parent β $$ Hincl Hparent
    isimp only [← local_ctx_at_one L] at HL
    imod aliveA ⊤ 1 CoPset.subseteq_top $$ HE HL with ⟨%q, Hα, Hrestore⟩
    isimp only [show (refType β ty).own = refOwnership β ty from rfl] at Hborrow
    imod ref_share β ty α tid orig q ⊤ CoPset.subseteq_top $$ HLft Hborrow Hα with ⟨Hshared, Hα⟩
    imod Hrestore $$ Hα with HL
    isimp only [local_ctx_at_one L] at HL
    imodintro
    isimp only [show refMapBorrowMapped (Value.lit (.loc orig)).toExpr =
      Expr.app (Value.recursive .anon [.anon] markerTail markerClosed).toExpr [(Value.lit .poison).toExpr] from rfl]
    iapply wp_rec_one .anon .anon markerTail markerClosed (.lit .poison)
    inext
    isimp only [show unaryBody .anon .anon markerTail (.lit .poison) = markerTail from rfl, markerTail]
    iapply wp_new_then [] L tid 1 after (by simp [after]) post $$ HLft HE Hpool HL [Hshared Hback Hfree]
    iintro %r Hpool HL Hr
    let retBody := refMapDropAfterRead gv.toExpr (.var "field")
    have retClosed : retBody.Closed (Binder.names [.anon, .named "field"]) := by simp [retBody]
    let ret := Value.recursive .anon [.named "field"] retBody retClosed
    let jump := Expr.app refDeref.toExpr [ret.toExpr, r.toExpr]
    have inst : after.subst "r" r.toExpr = .letIn .anon (.write .na1 r.toExpr gv.toExpr) jump := by
      have retExpr : ret.toExpr = Expr.recursive .anon [.named "field"] retBody := rfl
      simp [after, jump, retExpr, retBody]
    isimp only [inst]
    let src := sharedRef α (refType β ty)
    have refOwn : src.own tid [gv] = refShared β ty α tid orig := rfl
    isimp only [← refOwn] at Hshared
    iapply wp_store_single_box_then src.own tid gv r jump (by simp [jump]) post $$
      Hr Hshared [Hpool HL Hback Hfree]
    iintro Harg
    have refBox : packedBox (sharedRef α (refType β ty)) = boxOwnership 1 src.own := rfl
    isimp only [← refBox] at Harg
    isimp only [jump]
    iapply wp_ref_deref_call [] L α β ty aliveA tid ret r post $$
      HLft HE Hincl Hpool HL Harg [Hback Hfree]
    iintro %result Hpool HL Hresult
    have retSubst : retBody.substValues [.anon, .named "field"] [ret, result] =
        some (refMapDropAfterRead gv.toExpr result.toExpr) := by simp [retBody, Expr.substValues, Expr.substList]
    have retBeta : (▷ WP (refMapDropAfterRead gv.toExpr result.toExpr) {{ post }}) ⊢
        WP (Expr.app ret.toExpr [result.toExpr]) {{ post }} :=
      wp_rec_values .anon [.named "field"] retBody retClosed [result] retSubst post
    iapply retBeta
    inext
    isimp only [show gv.toExpr = Expr.lit (.loc orig) from rfl, post]
    iapply wp_drop_after_read α β tid orig result $$ HLft Hpool HL Hresult Hfree Hback
  all_goals
    isimp only [packedBox, boxOwnership] at Hguard
    icases Hguard with ⟨⟩


private theorem wp_map_project_guard (β : Lft) (tid : NaInvPoolName) (g : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (refType β refMapBoolPair) tid [g] -∗
      WP (Expr.app refMapGuardCont.toExpr [g.toExpr]) {{ _v, True }} := by
  let post : Value → IProp GF := fun _ => iprop(True)
  let body := refMapProjectGuard (.var "guard")
  have subst : body.substValues [.anon, .named "guard"] [refMapGuardCont, g] =
      some (refMapProjectGuard g.toExpr) := by simp [body, Expr.substValues, Expr.substList]
  have beta : (▷ WP (refMapProjectGuard g.toExpr) {{ post }}) ⊢
      WP (Expr.app refMapGuardCont.toExpr [g.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "guard"] body refMapGuardCont.closed [g] subst post
  let input := refMapBoolPair (GF := GF)
  let output := boolPacked (GF := GF)
  let env := packedUnit (GF := GF)
  let iw : TyWf input := ⟨[], []⟩
  let ow : TyWf output := ⟨[], []⟩
  let ew : TyWf env := ⟨[], []⟩
  let E := (refMapParams input output env iw ow ew β).external β
  let tail := Expr.app (refMap refMapProjectSecond).toExpr [refMapMappedCont.toExpr, g.toExpr, .var "r"]
  iintro #HLft Hpool HL Hguard
  iapply beta
  inext
  ihave #HE : externalCtx (GF := GF) E $$ []
  · isimp only [show E = [(β, β), (β, β)] from rfl, externalCtx]
    ihave #Hrefl : lifetimeIncl (GF := GF) β β $$ []
    · iapply (show ⊢ lifetimeIncl (GF := GF) β β from lft_incl_refl G.atomicName β)
    iframe Hrefl
  isimp only [show refMapProjectGuard g.toExpr = .letIn (.named "r") (newExpr 0) tail from rfl]
  iapply wp_new_then E [(β, [])] tid 0 tail (by simp [tail]) post $$ HLft HE Hpool HL [Hguard]
  iintro %r Hpool HL Hr
  have inst : tail.subst "r" r.toExpr =
      Expr.app (refMap refMapProjectSecond).toExpr [refMapMappedCont.toExpr, g.toExpr, r.toExpr] := by
    simp [tail]
  isimp only [inst]
  iapply wp_ref_map_call input output env iw ow ew β β tid refMapProjectSecond refMapMappedCont g r
    ref_map_project_second_type $$ HLft HE Hpool HL [Hguard] [Hr] []
  · iexact Hguard
  · cases r
    case' lit literal => cases literal
    case lit.loc l =>
      isimp only [show packedBox env = boxOwnership 0 unitOwnership from rfl]
      iapply (box_unit_ownership tid (.lit (.loc l))).mpr
      iunfold boxUnitOwn
      ipureintro
      exact ⟨l, rfl⟩
    all_goals
      iunfold boxOwnership at Hr
      icases Hr with ⟨⟩
  iintro Hpool HL Hguard
  ihave Hdone := wp_ref_map_deref_drop β tid g $$ HLft Hpool HL [Hguard]
  · iexact Hguard
  iapply wp_wand $$ Hdone
  iintro %_ _
  itrivial

theorem wp_refcell_acquire_map_deref_drop (β : Lft) (tid : NaInvPoolName) (x : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (sharedRef β (refcellType refMapBoolPair)) tid [x] -∗
      WP (refcellAcquireMapDerefDrop x) {{ _v, True }} := by
  let post : Value → IProp GF := fun _ => iprop(True)
  iintro #HLft Hpool HL Hbox
  iunfold refcellAcquireMapDerefDrop
  iapply wp_refcell_reader_call β refMapBoolPair tid refMapOptionCont x $$ HLft Hpool HL Hbox []
  iintro %r Hpool HL Hbox
  let body := optionCaseGuard (some refMapGuardCont) (.var "option")
  have subst : body.substValues [.anon, .named "option"] [refMapOptionCont, r] =
      some (optionCaseGuard (some refMapGuardCont) r.toExpr) := by
    simp [body, Expr.substValues, Expr.substList]
  have inspect : (▷ WP (optionCaseGuard (some refMapGuardCont) r.toExpr) {{ post }}) ⊢
      WP (Expr.app refMapOptionCont.toExpr [r.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "option"] body refMapOptionCont.closed [r] subst post
  iapply inspect
  inext
  isimp only [show refOption β (refMapBoolPair (GF := GF)) = packedSum [packedUnit, refType β refMapBoolPair] from rfl] at Hbox
  iapply wp_option_case_sized_guard β (refType β refMapBoolPair) rfl tid r (some refMapGuardCont) post $$
    HLft Hpool HL Hbox [] []
  · iintro _ _
    itrivial
  iintro %g Hpool HL Hguard
  iunfold optionGuardCall
  iapply wp_map_project_guard β tid g $$ HLft Hpool HL Hguard

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
