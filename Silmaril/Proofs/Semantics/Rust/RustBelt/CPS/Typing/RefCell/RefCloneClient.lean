module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Clone.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.AcquireClient
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefDrop
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ReaderRelease
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Acquire.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Clone.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Cell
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

attribute [local simp] closed_value_at fixed_value refCloneDropOriginal refCloneDropBoth
  refCloneEnd refCloneCall refCloneBox refCloneStart optionCaseGuard optionSomeGuard optionCopyGuard
  optionWithGuard optionGuardCall optionDropNone deleteExpr newExpr memcpyExpr sumPayloadPath
  newLifetimeExpr endLifetimeExpr Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed
  Expr.substBinder Expr.subst Expr.substEach Binder.names Binder.name? List.filterMap

private noncomputable def dropPost (β : Lft) (tid : NaInvPoolName) (v : Value) : IProp GF :=
  iprop(⌜v = .lit (.int 1)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx [(β, [])])

variable [ElemG GF (constOF RefCellGhost)]

private theorem wp_drop_cloned_pair (β : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (orig copy : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (refType β ty) tid [orig] -∗ packedBox (refType β ty) tid [copy] -∗
      WP (refCloneDropBoth orig.toExpr copy.toExpr) {{ dropPost β tid }} := by
  let body := refCloneDropOriginal orig.toExpr
  let post := dropPost (GF := GF) β tid
  have closed : body.Closed (Binder.names [.anon, .anon]) := by simp [body]
  let next : Value := .recursive .anon [.anon] body closed
  iintro #HLft Hpool HL Horig Hcopy
  isimp only [show refCloneDropBoth orig.toExpr copy.toExpr =
    Expr.app refDrop.toExpr [next.toExpr, copy.toExpr] from rfl]
  iapply wp_ref_drop_call β ty tid next copy post $$ HLft Hpool HL Hcopy [Horig]
  iintro %u Hpool HL _
  have beta : (▷ WP body {{ post }}) ⊢ WP (Expr.app next.toExpr [u.toExpr]) {{ post }} :=
    wp_rec_values .anon [.anon] body closed [u] rfl post
  iapply beta
  inext
  isimp only [body, refCloneDropOriginal]
  iapply wp_ref_drop_call β ty tid optionDropDone orig post $$ HLft Hpool HL Horig []
  iintro %u Hpool HL _
  have done : (▷ WP (Expr.lit (.int 1)) {{ post }}) ⊢
      WP (Expr.app optionDropDone.toExpr [u.toExpr]) {{ post }} :=
    wp_rec_values .anon [.anon] (.lit (.int 1)) rfl [u] rfl post
  iapply done
  inext
  iapply wp_value (show Language.IntoVal (.lit (.int 1) : Expr) (.lit (.int 1)) from ⟨rfl⟩)
  iunfold post, dropPost
  iframe Hpool HL
  ipureintro
  rfl

private theorem wp_end_clone_loan (α β : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (orig : Location) (copy : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [β]), (β, [])] -∗
      packedBox (refType β ty) tid [copy] -∗ ▷ freeable orig 1 2 -∗
      (lft_dead G.atomicName α ={⊤}=∗ ▷ ownedCells orig (refType β ty).own tid) -∗
      WP (refCloneEnd (.lit (.loc orig)) copy.toExpr) {{ dropPost β tid }} := by
  let ov : Value := .lit (.loc orig)
  let tail := refCloneDropBoth ov.toExpr copy.toExpr
  let post := dropPost (GF := GF) β tid
  have closed : tail.Closed [] := by simp [tail]
  let next := Value.recursive .anon [.anon] tail closed
  have bind : WP endLifetimeExpr {{ w, WP (Expr.app next.toExpr [w.toExpr]) {{ post }} }} ⊢
      WP (Expr.letIn .anon endLifetimeExpr tail) {{ post }} :=
    wp_bind (EvContext.fill ([.appR next [] []] : CPS.Context))
  iintro #HLft Hpool HL Hcopy Hfree Hback
  isimp only [show localCtx (GF := GF) [(α, [β]), (β, [])] =
    iprop(localLifetime α [β] ∗ localCtx [(β, [])]) from rfl] at HL
  icases HL with ⟨Hlocal, HL⟩
  iunfold localLifetime at Hlocal
  icases Hlocal with ⟨%fresh, %shape, Htok, #Hend⟩
  ihave Hdeath : (|={⊤}[∅]▷=> lft_dead G.atomicName fresh) $$ [Htok]
  · iapply step_fupd_mask_mono LawfulSet.subset_refl CoPset.subseteq_top
    iapply Hend $$ Htok
  isimp only [show refCloneEnd (.lit (.loc orig)) copy.toExpr = .letIn .anon endLifetimeExpr tail from rfl]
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
  imod Hback $$ HdeadScope with Horig
  imodintro
  isimp only [next]
  iapply wp_rec_one .anon .anon tail closed (.lit .poison)
  inext
  isimp only [show unaryBody .anon .anon tail (.lit .poison) = tail from rfl]
  iapply wp_drop_cloned_pair β ty tid ov copy $$ HLft Hpool HL [Horig Hfree] Hcopy
  isimp only [ov, packedBox, show (refType β ty).size = 2 from rfl, boxOwnership]
  iunfold ownedCells at Horig
  isplitr [Hfree]
  · iapply later_intro $$ Horig
  · iapply later_intro $$ Hfree

theorem wp_ref_clone_guard_drop (β : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (orig : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (refType β ty) tid [orig] -∗
      WP (Expr.app refCloneGuardCont.toExpr [orig.toExpr])
        {{ v, ⌜v = .lit (.int 1)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx [(β, [])] }} := by
  let body := refCloneStart (.var "guard")
  let post := dropPost (GF := GF) β tid
  have subst : body.substValues [.anon, .named "guard"] [refCloneGuardCont, orig] =
      some (refCloneStart orig.toExpr) := by simp [body, Expr.substValues, Expr.substList]
  have beta : (▷ WP (refCloneStart orig.toExpr) {{ post }}) ⊢
      WP (Expr.app refCloneGuardCont.toExpr [orig.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "guard"] body refCloneGuardCont.closed [orig] subst post
  change ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
    packedBox (refType β ty) tid [orig] -∗ WP (Expr.app refCloneGuardCont.toExpr [orig.toExpr]) {{ post }}
  iintro #HLft Hpool HL Horig
  iapply beta
  inext
  cases orig
  case' lit literal => cases literal
  case lit.loc guard =>
    let gv : Value := .lit (.loc guard)
    let markerTail := refCloneBox gv.toExpr
    have markerClosed : markerTail.Closed [] := by simp [markerTail]
    iapply fupd_wp
    ihave #Hregistry := HLft
    iunfold lftCtx at Hregistry
    imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ CoPset.subseteq_top $$
      Hregistry with ⟨%a, Htok, #Hend⟩
    let fresh : Lft := {a}
    let α := lft_intersect ([β].foldr lft_intersect static) fresh
    let L : LocalCtx := [(α, [β]), (β, [])]
    isimp only [packedBox, show (refType β ty).size = 2 from rfl, boxOwnership] at Horig
    icases Horig with ⟨Hcells, Hfree⟩
    ihave Hcells : (▷ ownedCells guard (refType β ty).own tid) $$ [Hcells]
    · iunfold ownedCells
      iexact Hcells
    imod bor_create G.atomicName G.intersectionName α (ownedCells guard (refType β ty).own tid) ⊤
      CoPset.subseteq_top $$ Hregistry Hcells with ⟨Hborrow, Hback⟩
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
    isimp only [← local_ctx_at_one L] at HL
    imod aliveA ⊤ 1 CoPset.subseteq_top $$ HE HL with ⟨%q, Hα, Hrestore⟩
    isimp only [show (refType β ty).own = refOwnership β ty from rfl] at Hborrow
    imod ref_share β ty α tid guard q ⊤ CoPset.subseteq_top $$ HLft Hborrow Hα with ⟨Hshared, Hα⟩
    imod Hrestore $$ Hα with HL
    isimp only [local_ctx_at_one L] at HL
    imodintro
    isimp only [show refCloneStart (Value.lit (.loc guard)).toExpr =
      Expr.app (Value.recursive .anon [.anon] markerTail markerClosed).toExpr
        [(Value.lit .poison).toExpr] from rfl]
    iapply wp_rec_one .anon .anon markerTail markerClosed (.lit .poison)
    inext
    isimp only [show unaryBody .anon .anon markerTail (.lit .poison) = markerTail from rfl]
    let tail := Expr.letIn .anon (.write .na1 (.var "r") gv.toExpr) (refCloneCall gv.toExpr (.var "r"))
    isimp only [show markerTail = .letIn (.named "r") (newExpr 1) tail from rfl]
    iapply wp_new_then [] L tid 1 tail (by simp [tail]) post $$ HLft HE Hpool HL [Hshared Hback Hfree]
    iintro %r Hpool HL Hr
    let retBody := refCloneEnd gv.toExpr (.var "clone")
    have retClosed : retBody.Closed (Binder.names [.anon, .named "clone"]) := by simp [retBody]
    let ret := Value.recursive .anon [.named "clone"] retBody retClosed
    let jump := Expr.app refClone.toExpr [ret.toExpr, r.toExpr]
    have inst : tail.subst "r" r.toExpr = .letIn .anon (.write .na1 r.toExpr gv.toExpr) jump := by
      have retExpr : ret.toExpr = Expr.recursive .anon [.named "clone"] retBody := rfl
      simp [tail, jump, retExpr, retBody]
    isimp only [inst]
    let src := sharedRef α (refType β ty)
    have refOwn : src.own tid [gv] = refShared β ty α tid guard := rfl
    isimp only [← refOwn] at Hshared
    iapply wp_store_single_box_then src.own tid gv r jump (by simp [jump]) post $$
      Hr Hshared [Hpool HL Hback Hfree]
    iintro Harg
    have refBox : packedBox (sharedRef α (refType β ty)) = boxOwnership 1 src.own := rfl
    isimp only [← refBox] at Harg
    isimp only [jump]
    iapply wp_ref_clone_call [] L α β ty aliveA aliveB tid ret r post $$
      HLft HE Hpool HL Harg [Hback Hfree]
    iintro %copy Hpool HL Hcopy
    have retSubst : retBody.substValues [.anon, .named "clone"] [ret, copy] =
        some (refCloneEnd gv.toExpr copy.toExpr) := by simp [retBody, Expr.substValues, Expr.substList]
    have retBeta : (▷ WP (refCloneEnd gv.toExpr copy.toExpr) {{ post }}) ⊢
        WP (Expr.app ret.toExpr [copy.toExpr]) {{ post }} :=
      wp_rec_values .anon [.named "clone"] retBody retClosed [copy] retSubst post
    iapply retBeta
    inext
    isimp only [show gv.toExpr = Expr.lit (.loc guard) from rfl, post]
    iapply wp_end_clone_loan α β ty tid guard copy $$ HLft Hpool HL Hcopy Hfree Hback
  all_goals
    isimp only [packedBox, boxOwnership] at Horig
    icases Horig with ⟨⟩

theorem wp_refcell_acquire_clone_drop (β : Lft) (ty : PackedType GF) (tid : NaInvPoolName) (x : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (sharedRef β (refcellType ty)) tid [x] -∗
      WP (refcellAcquireCloneDrop x) {{ _v, ⌜True⌝ }} := by
  let post : Value → IProp GF := fun _ => iprop(⌜True⌝)
  iintro #HLft Hpool HL Hbox
  iunfold refcellAcquireCloneDrop
  iapply wp_refcell_reader_call β ty tid refCloneOptionCont x $$ HLft Hpool HL Hbox []
  iintro %r Hpool HL Hbox
  let body := optionCaseGuard (some refCloneGuardCont) (.var "option")
  have subst : body.substValues [.anon, .named "option"] [refCloneOptionCont, r] =
      some (optionCaseGuard (some refCloneGuardCont) r.toExpr) := by
    simp [body, Expr.substValues, Expr.substList]
  have inspect : (▷ WP (optionCaseGuard (some refCloneGuardCont) r.toExpr) {{ post }}) ⊢
      WP (Expr.app refCloneOptionCont.toExpr [r.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "option"] body refCloneOptionCont.closed [r] subst post
  iapply inspect
  inext
  isimp only [show refOption β ty = packedSum [packedUnit, refType β ty] from rfl] at Hbox
  iapply wp_option_case_sized_guard β (refType β ty) rfl tid r (some refCloneGuardCont) post $$
    HLft Hpool HL Hbox [] []
  · iintro _ _
    itrivial
  iintro %g Hpool HL Hguard
  iunfold optionGuardCall
  ihave Hdone := wp_ref_clone_guard_drop β ty tid g $$ HLft Hpool HL Hguard
  iapply wp_wand $$ Hdone
  iintro %_ _
  itrivial

/-- With exactly the two reader loans represented by the count authority,
the two physical decrements return the idle payload. The actual exclusive
store can then enter the writer state. -/
theorem wp_ref_drop_pair_then_exclusive (tid : NaInvPoolName) (l : Location) (γ : GName)
    (β ν : Lft) (ty : PackedType GF) (first second : Qp) :
    ⊢ lftCtx -∗ ▷ mapsto l 1 (.lit (.int 2)) -∗
      ▷ countAuthority γ (readingState ν (first + second) (oneReader + oneReader)) -∗
      ▷ refcellBranch tid l β ty (readingState ν (first + second) (oneReader + oneReader)) -∗
      lft_tok G.atomicName first ν -∗ readerFragment γ ν first oneReader -∗
      lft_tok G.atomicName second ν -∗ readerFragment γ ν second oneReader -∗
      WP (refDropCountThen (.lit (.loc l)) (refDropCountThen (.lit (.loc l)) (acquireCountStore l))) {{ v,
        ⌜v = .lit .poison⌝ ∗ ∃ writer, refcellInvariant tid l γ β ty ∗ exclusiveLoan tid l γ β writer ty }} := by
  let state := readingState ν second oneReader
  let rest := iprop(mapsto (GF := GF) l 1 (.lit (.int 1)) ∗ countAuthority γ state ∗
    refcellBranch tid l β ty state)
  let post : Value → IProp GF := fun v =>
    iprop(⌜v = .lit .poison⌝ ∗ ∃ writer, refcellInvariant tid l γ β ty ∗ exclusiveLoan tid l γ β writer ty)
  let acquire := acquireCountStore l
  let last := refDropCountThen (.lit (.loc l)) acquire
  have closed : last.Closed [] := by
    simp [last, acquire, acquireCountStore, refDropCountThen, refDropAfterCount]
  iintro #HLft Hcount Hauth Hbranch Hfirst Hfrag Hsecond Hlast
  iapply wp_ref_drop_observed_count l 2 rest last closed post $$
    Hcount [Hauth Hbranch Hfirst Hfrag] [Hsecond Hlast]
  · inext
    iintro Hcount
    have update := refcell_reader_release_more_step (GF := GF) tid l γ β ν ty first second oneReader
    simp only [show stateCount (readingState ν (first + second) (oneReader + oneReader)) - 1 = (2 : Int) - 1 from rfl,
      show stateCount (readingState ν second oneReader) = 1 from rfl] at update
    iunfold rest, state
    iapply update $$ Hcount Hauth Hbranch Hfirst Hfrag
  iunfold rest, state
  iintro ⟨Hcount, Hauth, Hbranch⟩
  isimp only [last]
  iapply wp_ref_drop_observed_count l 1 (refcellIdle tid l γ β ty) acquire (by simp [acquire, acquireCountStore])
    post $$ [Hcount] [Hauth Hbranch Hsecond Hlast] []
  · iapply later_intro $$ Hcount
  · inext
    iintro Hcount
    isimp only [show (1 : Int) - 1 = 0 from rfl] at Hcount
    iapply refcell_reader_release_last_idle tid l γ β ν ty second $$ Hcount Hauth Hbranch Hsecond Hlast
  iintro Hidle
  isimp only [acquire, post]
  iapply wp_refcell_acquire_zero tid l γ β ty ⊤ CoPset.subseteq_top $$ HLft [Hidle]
  iapply later_intro $$ Hidle

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
