module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.GetMut.Client.Defs
public import Iris.Instances.Lib.GhostVar

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.GetMut.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Cell Shared.UniqueRef
open Iris Iris.BI Iris.OFE Iris.Std Iris.ProgramLogic Lifetime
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

attribute [local simp] closed_value_at fixed_value refcellGetMutExtract refcellGetMutEnd
  refcellGetMutSet refcellGetMutUse refcellGetMutCall refcellGetMutBox refcellGetMutStart refcellBoolDone
  newLifetimeExpr endLifetimeExpr newExpr deleteExpr Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed
  Expr.substBinder Expr.subst Expr.substEach Binder.names Binder.name? List.filterMap

private def flagValue (b : Bool) : Value := .lit (.int (if b then 1 else 0))

variable [GhostVarG GF Bool]

private def flagHalf (γ : GName) (b : Bool) : IProp GF :=
  ghost_var γ (.own (1 : Qp).half) b

/-- A private Boolean client type. One half of an agreement variable follows
the owned payload so the final read can certify the exact written value. -/
private def trackedOwn (γ : GName) : Ownership GF :=
  fun _ vs => iprop(∃ b : Bool, ⌜vs = [flagValue b]⌝ ∗ flagHalf γ b)

omit [TypeG GF] in
private theorem tracked_size (γ : GName) : OwnershipHasSize (trackedOwn (GF := GF) γ) 1 := by
  intro tid vs
  iunfold trackedOwn
  iintro ⟨%_, %shape, _⟩
  ipureintro
  simp [shape]

private noncomputable def trackedBool (γ : GName) : PackedType GF :=
  let own := trackedOwn (GF := GF) γ
  packPointee
    { own := own
      shared := fun κ tid l => naBorrow κ tid (shrCellN l) (ownedCells l own tid)
      shared_persistent := fun _ _ _ => inferInstance
      share := by
        intro κ tid l q E hE
        iintro _ Hbor Htok
        imod bor_na κ tid (shrCellN l) (ownedCells l own tid) E hE $$ Hbor with Hshr
        imodintro
        iframe Hshr Htok
      shorten := fun κ' κ tid l =>
        na_bor_shorten κ κ' tid (shrCellN l) (ownedCells l own tid) }
    1 (tracked_size γ)

private noncomputable def clientPost (L : LocalCtx) (tid : NaInvPoolName) (v : Value) : IProp GF :=
  iprop(⌜v = .lit (.int 1)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx L)

private theorem wp_set_tracked (E : ExternalCtx) (L : LocalCtx) (α : Lft) (tid : NaInvPoolName)
    (alive : LocalLifetimeAlive (GF := GF) E L α) (γ : GName) (p : Value)
    (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ localCtx L -∗ flagHalf γ false -∗ uniqOwnership α (trackedOwn γ) tid [p] -∗
      (localCtx L -∗ flagHalf γ true -∗ WP tail {{ post }}) -∗
      WP (Expr.letIn .anon (.write .na1 p.toExpr (.lit (.int 1))) tail) {{ post }} := by
  iintro #HLft #HE HL Hflag Huniq Hnext
  cases p
  case' lit literal => cases literal
  case lit.loc l =>
    let payload := ownedCells l (trackedOwn (GF := GF) γ) tid
    ihave #Hctx := HLft
    iunfold lftCtx at Hctx
    iunfold uniqOwnership at Huniq
    iapply fupd_wp
    isimp only [← local_ctx_at_one L] at HL
    imod alive ⊤ 1 CoPset.subseteq_top $$ HE HL with ⟨%q, Htok, Hrestore⟩
    imod bor_acc G.atomicName G.intersectionName α payload q ⊤ CoPset.subseteq_top $$
      Hctx Huniq Htok with ⟨Hcells, Hclose⟩
    iunfold payload, ownedCells at Hcells
    icases Hcells with ⟨%vs, Hcells, Hown⟩
    iunfold trackedOwn at Hown
    icases Hown with ⟨%b, Hlayout, Hvar⟩
    imod Hlayout with %layout
    subst vs
    have vec : mapstoVec (GF := GF) l 1 [flagValue b] =
        iprop(mapsto l 1 (flagValue b) ∗ mapstoVec (l.shift 1) 1 []) := rfl
    isimp only [vec] at Hcells
    icases later_sep.mp $$ Hcells with ⟨Hcell, _⟩
    imodintro
    iapply wp_spawn_let .anon _ tail closed
    isimp only [show (Value.lit (.loc l)).toExpr = Expr.lit (.loc l) from rfl]
    ihave Hwrite := wp_write_na ⊤ l (flagValue b)
      (show (Expr.lit (.int 1)).toValue = some (flagValue true) from rfl) $$ Hcell
    iapply wp_wand $$ Hwrite
    iintro %_ ⟨_, Hcell⟩
    inext
    iunfold Expr.substBinder
    iapply fupd_wp
    iunfold flagHalf at Hvar Hflag
    imod ghost_var_update_halves true γ b false $$ Hvar Hflag with ⟨Hvar, Hflag⟩
    imod Hclose $$ [Hcell Hvar] with ⟨_, Htok⟩
    · inext
      iunfold payload, ownedCells
      iexists [flagValue true]
      isplitl [Hcell]
      · iunfold mapstoVec
        iframe Hcell
        iunfold mapstoVec
        itrivial
      · iunfold trackedOwn
        iexists true
        iunfold flagHalf
        iframe Hvar
        ipureintro
        rfl
    imod Hrestore $$ Htok with HL
    isimp only [local_ctx_at_one L] at HL
    imodintro
    iapply Hnext $$ HL [Hflag]
    iunfold flagHalf
    iexact Hflag
  all_goals
    iunfold uniqOwnership at Huniq
    icases Huniq with ⟨⟩

variable [ElemG GF (constOF RefCellGhost)]

private theorem wp_extract_tracked (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (γ : GName) (cell : Value) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      flagHalf γ true -∗ packedBox (refcellType (trackedBool γ)) tid [cell] -∗
      WP (refcellGetMutExtract cell.toExpr) {{ clientPost L tid }} := by
  let ty := trackedBool (GF := GF) γ
  let post := clientPost (GF := GF) L tid
  iintro #HLft #HE Hpool HL Hflag Hcell
  isimp only [show refcellGetMutExtract cell.toExpr =
    Expr.app (refcellIntoInner ty.size).toExpr [refcellBoolReturn.toExpr, cell.toExpr] from rfl]
  iapply wp_refcell_into_inner_call E L tid ty refcellBoolReturn cell post $$ HLft HE Hpool HL Hcell [Hflag]
  iintro %r Hpool HL Hr
  let body := refcellBoolDone (.var "result")
  have subst : body.substValues [.anon, .named "result"] [refcellBoolReturn, r] =
      some (refcellBoolDone r.toExpr) := by simp [body, Expr.substValues, Expr.substList]
  have beta : (▷ WP (refcellBoolDone r.toExpr) {{ post }}) ⊢
      WP (Expr.app refcellBoolReturn.toExpr [r.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "result"] body refcellBoolReturn.closed [r] subst post
  iapply beta
  inext
  have layout : packedBox ty = boxOwnership 1 (trackedOwn γ) := rfl
  isimp only [layout] at Hr
  let tail := Expr.letIn .anon (deleteExpr 1 r.toExpr) (.var "flag")
  isimp only [show refcellBoolDone r.toExpr = .letIn (.named "flag") (.read .na1 r.toExpr) tail from rfl]
  iapply wp_load_single_box_then (trackedOwn γ) (tracked_size γ) tid r "flag" tail (by simp [tail])
    post $$ Hr [Hflag Hpool HL]
  iintro %value Hown Hr
  iunfold trackedOwn at Hown
  icases Hown with ⟨%b, %shape, Hvar⟩
  iunfold flagHalf at Hflag Hvar
  ihave %same := ghost_var_agree γ b _ true _ $$ Hvar Hflag
  subst b
  have val : value = .lit (.int 1) := by simpa [flagValue] using shape
  subst value
  let one : Value := .lit (.int 1)
  have inst : tail.subst "flag" (Value.lit (.int 1)).toExpr =
      .letIn .anon (deleteExpr 1 r.toExpr) one.toExpr := by simp [tail, one]
  isimp only [inst]
  iapply wp_delete_then E L tid 1 (uninitOwnership 1) (uninit_ownership_has_size 1) r
    one.toExpr one.closed post $$ HLft HE Hpool HL Hr []
  iintro Hpool HL
  iapply wp_value (show Language.IntoVal one.toExpr one from ⟨rfl⟩)
  iunfold post, clientPost
  iframe Hpool HL
  ipureintro
  rfl

private theorem wp_end_extract (E : ExternalCtx) (L : LocalCtx) (α : Lft) (tid : NaInvPoolName)
    (γ : GName) (cell : Location) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx ((α, []) :: L) -∗
      flagHalf γ true -∗ ▷ freeable cell 1 2 -∗
      (lft_dead G.atomicName α ={⊤}=∗ ▷ ownedCells cell (refcellType (trackedBool γ)).own tid) -∗
      WP (Expr.letIn .anon endLifetimeExpr (refcellGetMutExtract (.lit (.loc cell)))) {{ clientPost L tid }} := by
  let gv : Value := .lit (.loc cell)
  let tail := refcellGetMutExtract gv.toExpr
  let post := clientPost (GF := GF) L tid
  have closed : tail.Closed [] := by simp [tail]
  let next := Value.recursive .anon [.anon] tail closed
  have bind : WP endLifetimeExpr {{ w, WP (Expr.app next.toExpr [w.toExpr]) {{ post }} }} ⊢
      WP (Expr.letIn .anon endLifetimeExpr tail) {{ post }} :=
    wp_bind (EvContext.fill ([.appR next [] []] : CPS.Context))
  iintro #HLft #HE Hpool HL Hflag Hfree Hback
  isimp only [show localCtx (GF := GF) ((α, []) :: L) = iprop(localLifetime α [] ∗ localCtx L) from rfl] at HL
  icases HL with ⟨Hlocal, HL⟩
  iunfold localLifetime at Hlocal
  icases Hlocal with ⟨%fresh, %shape, Htok, #Hend⟩
  ihave Hdeath : (|={⊤}[∅]▷=> lft_dead G.atomicName fresh) $$ [Htok]
  · iapply step_fupd_mask_mono LawfulSet.subset_refl CoPset.subseteq_top
    iapply Hend $$ Htok
  isimp only [show refcellGetMutExtract (.lit (.loc cell)) = tail from rfl]
  iapply bind
  iapply wp_step_fupd (E₁ := ⊤) (E₂ := ∅) (e := endLifetimeExpr) rfl LawfulSet.empty_subset $$ Hdeath
  iapply wp_end_lifetime
  inext
  iintro Hdead
  ihave HdeadScope : lft_dead G.atomicName α $$ [Hdead]
  · rw [shape]
    iapply (lft_dead_or G.atomicName ([].foldr lft_intersect static) fresh).mp
    iright
    iexact Hdead
  imod Hback $$ HdeadScope with Hcell
  imodintro
  isimp only [next]
  iapply wp_rec_one .anon .anon tail closed (.lit .poison)
  inext
  isimp only [show unaryBody .anon .anon tail (.lit .poison) = tail from rfl]
  isimp only [tail, post]
  iapply wp_extract_tracked E L tid γ gv $$ HLft HE Hpool HL Hflag [Hcell Hfree]
  isimp only [gv, packedBox, show (refcellType (trackedBool (GF := GF) γ)).size = 2 from rfl, boxOwnership]
  iunfold ownedCells at Hcell
  isplitr [Hfree]
  · iapply later_intro $$ Hcell
  · iapply later_intro $$ Hfree

private theorem wp_use_get_mut (E : ExternalCtx) (L : LocalCtx) (α : Lft) (tid : NaInvPoolName)
    (γ : GName) (cell : Location) (r : Value) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx ((α, []) :: L) -∗
      flagHalf γ false -∗ packedBox (packedUniqueRef α (trackedBool γ)) tid [r] -∗
      ▷ freeable cell 1 2 -∗
      (lft_dead G.atomicName α ={⊤}=∗ ▷ ownedCells cell (refcellType (trackedBool γ)).own tid) -∗
      WP (refcellGetMutUse (.lit (.loc cell)) r.toExpr) {{ clientPost L tid }} := by
  let inner : LocalCtx := (α, []) :: L
  let ty := trackedBool (GF := GF) γ
  let cv : Value := .lit (.loc cell)
  let tail := refcellGetMutSet cv.toExpr r.toExpr (.var "p")
  let post := clientPost (GF := GF) L tid
  have alive : LocalLifetimeAlive (GF := GF) E inner α :=
    lctx_lft_alive_local E inner α [] (by simp [inner]) (by simp)
  iintro #HLft #HE Hpool HL Hflag Hr Hfree Hback
  have box : packedBox (packedUniqueRef α (trackedBool (GF := GF) γ)) =
      boxOwnership 1 (uniqOwnership α (trackedOwn γ)) := rfl
  isimp only [box] at Hr
  isimp only [show refcellGetMutUse (.lit (.loc cell)) r.toExpr =
    .letIn (.named "p") (.read .na1 r.toExpr) tail from rfl]
  iapply wp_load_single_box_then (uniqOwnership α (trackedOwn γ)) (owned_size (packedUniqueRef α ty))
    tid r "p" tail (by simp [tail]) post $$ Hr [Hpool HL Hflag Hfree Hback]
  iintro %p Huniq Hr
  let cleanup := refcellGetMutEnd cv.toExpr r.toExpr
  have inst : tail.subst "p" p.toExpr = .letIn .anon (.write .na1 p.toExpr (.lit (.int 1))) cleanup := by
    simp [tail, cleanup]
  isimp only [inst]
  iapply wp_set_tracked E inner α tid alive γ p cleanup (by simp [cleanup]) post $$
    HLft HE HL Hflag Huniq [Hpool Hr Hfree Hback]
  iintro HL Hflag
  let finish := Expr.letIn .anon endLifetimeExpr (refcellGetMutExtract cv.toExpr)
  isimp only [show cleanup = .letIn .anon (deleteExpr 1 r.toExpr) finish from rfl]
  iapply wp_delete_then E inner tid 1 (uninitOwnership 1) (uninit_ownership_has_size 1) r
    finish (by simp [finish]) post $$ HLft HE Hpool HL Hr [Hflag Hfree Hback]
  iintro Hpool HL
  isimp only [show finish = .letIn .anon endLifetimeExpr (refcellGetMutExtract (.lit (.loc cell))) from rfl, post]
  iapply wp_end_extract E L α tid γ cell $$ HLft HE Hpool HL Hflag Hfree Hback

private theorem wp_get_mut_start (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (γ : GName) (cell : Value) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      flagHalf γ false -∗ packedBox (refcellType (trackedBool γ)) tid [cell] -∗
      WP (Expr.app refcellGetMutClientCont.toExpr [cell.toExpr]) {{ clientPost L tid }} := by
  let body := refcellGetMutStart (.var "cell")
  let post := clientPost (GF := GF) L tid
  have subst : body.substValues [.anon, .named "cell"] [refcellGetMutClientCont, cell] =
      some (refcellGetMutStart cell.toExpr) := by simp [body, Expr.substValues, Expr.substList]
  have beta : (▷ WP (refcellGetMutStart cell.toExpr) {{ post }}) ⊢
      WP (Expr.app refcellGetMutClientCont.toExpr [cell.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "cell"] body refcellGetMutClientCont.closed [cell] subst post
  iintro #HLft #HE Hpool HL Hflag Hcell
  iapply beta
  inext
  cases cell
  case' lit literal => cases literal
  case lit.loc base =>
    let cv : Value := .lit (.loc base)
    let ty := trackedBool (GF := GF) γ
    let markerTail := refcellGetMutBox cv.toExpr
    have markerClosed : markerTail.Closed [] := by simp [markerTail]
    iapply fupd_wp
    ihave #Hregistry := HLft
    iunfold lftCtx at Hregistry
    imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ CoPset.subseteq_top $$
      Hregistry with ⟨%a, Htok, #Hend⟩
    let fresh : Lft := {a}
    let α := lft_intersect static fresh
    let inner : LocalCtx := (α, []) :: L
    let whole := refcellType ty
    have box : packedBox (refcellType (trackedBool (GF := GF) γ)) = boxOwnership 2 whole.own := rfl
    isimp only [box, boxOwnership] at Hcell
    icases Hcell with ⟨Hcells, Hfree⟩
    ihave Hcells : (▷ ownedCells base whole.own tid) $$ [Hcells]
    · iunfold ownedCells
      iexact Hcells
    imod bor_create G.atomicName G.intersectionName α (ownedCells base whole.own tid) ⊤
      CoPset.subseteq_top $$ Hregistry Hcells with ⟨Hborrow, Hback⟩
    ihave HL : localCtx inner $$ [HL Htok]
    · isimp only [show localCtx (GF := GF) inner = iprop(localLifetime α [] ∗ localCtx L) from rfl]
      isplitr [HL]
      · iunfold localLifetime
        iexists fresh
        iframe Htok Hend
        ipureintro
        rfl
      · iexact HL
    imodintro
    isimp only [show refcellGetMutStart (Value.lit (.loc base)).toExpr =
      Expr.app (Value.recursive .anon [.anon] markerTail markerClosed).toExpr
        [(Value.lit .poison).toExpr] from rfl]
    iapply wp_rec_one .anon .anon markerTail markerClosed (.lit .poison)
    inext
    isimp only [show unaryBody .anon .anon markerTail (.lit .poison) = markerTail from rfl]
    let allocTail := Expr.letIn .anon (.write .na1 (.var "r") cv.toExpr) (refcellGetMutCall cv.toExpr (.var "r"))
    isimp only [show markerTail = .letIn (.named "r") (newExpr 1) allocTail from rfl]
    iapply wp_new_then E inner tid 1 allocTail (by simp [allocTail]) post $$
      HLft HE Hpool HL [Hborrow Hback Hfree Hflag]
    iintro %r Hpool HL Hr
    let retBody := refcellGetMutUse cv.toExpr (.var "loan")
    have retClosed : retBody.Closed (Binder.names [.anon, .named "loan"]) := by simp [retBody]
    let ret := Value.recursive .anon [.named "loan"] retBody retClosed
    let call := Expr.app refcellGetMut.toExpr [ret.toExpr, r.toExpr]
    have inst : allocTail.subst "r" r.toExpr = .letIn .anon (.write .na1 r.toExpr cv.toExpr) call := by
      have retExpr : ret.toExpr = Expr.recursive .anon [.named "loan"] retBody := rfl
      simp [allocTail, call, retExpr, retBody]
    isimp only [inst]
    have refOwn : (packedUniqueRef α whole).own tid [cv] =
        bor G.atomicName G.intersectionName α (ownedCells base whole.own tid) := rfl
    isimp only [← refOwn] at Hborrow
    iapply wp_store_single_box_then (packedUniqueRef α whole).own tid cv r call (by simp [call]) post $$
      Hr Hborrow [Hpool HL Hback Hfree Hflag]
    iintro Harg
    have refBox : packedBox (packedUniqueRef α whole) = boxOwnership 1 (packedUniqueRef α whole).own := rfl
    isimp only [← refBox] at Harg
    isimp only [call]
    iapply wp_refcell_get_mut_call α ty tid ret r post $$ HLft [Harg] [Hpool HL Hback Hfree Hflag]
    · iexact Harg
    iintro Hresult
    have retSubst : retBody.substValues [.anon, .named "loan"] [ret, r] =
        some (refcellGetMutUse cv.toExpr r.toExpr) := by simp [retBody, Expr.substValues, Expr.substList]
    have retBeta : (▷ WP (refcellGetMutUse cv.toExpr r.toExpr) {{ post }}) ⊢
        WP (Expr.app ret.toExpr [r.toExpr]) {{ post }} :=
      wp_rec_values .anon [.named "loan"] retBody retClosed [r] retSubst post
    iapply retBeta
    inext
    isimp only [show cv.toExpr = Expr.lit (.loc base) from rfl, post]
    iapply wp_use_get_mut E L α tid γ base r $$ HLft HE Hpool HL Hflag Hresult Hfree Hback
  all_goals
    isimp only [packedBox, boxOwnership] at Hcell
    icases Hcell with ⟨⟩

theorem wp_refcell_get_mut_client (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      WP refcellGetMutClient {{ v, ⌜v = .lit (.int 1)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx L }} := by
  let post := clientPost (GF := GF) L tid
  let tail := Expr.letIn .anon (.write .na1 (.var "r") (.lit (.int 0)))
    (.app (refcellNew 1).toExpr [refcellGetMutClientCont.toExpr, .var "r"])
  change ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
    WP (Expr.letIn (.named "r") (newExpr 1) tail) {{ post }}
  iintro #HLft #HE Hpool HL
  iapply fupd_wp
  imod ghost_var_alloc (GF := GF) false with ⟨%γ, Hvar⟩
  have halves := ghost_var_split (GF := GF) γ false (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at halves
  icases halves $$ Hvar with ⟨Hvar, Hflag⟩
  imodintro
  iapply wp_new_then E L tid 1 tail (by simp [tail]) post $$ HLft HE Hpool HL [Hvar Hflag]
  iintro %r Hpool HL Hr
  let zero := flagValue false
  let call := Expr.app (refcellNew 1).toExpr [refcellGetMutClientCont.toExpr, r.toExpr]
  have inst : tail.subst "r" r.toExpr = .letIn .anon (.write .na1 r.toExpr zero.toExpr) call := by
    have z : zero.toExpr = Expr.lit (.int 0) := rfl
    simp [tail, call, z]
  isimp only [inst]
  let ty := trackedBool (GF := GF) γ
  iapply wp_store_single_box_then (trackedOwn γ) tid zero r call (by simp [call]) post $$
    Hr [Hvar] [Hpool HL Hflag]
  · iunfold trackedOwn
    iexists false
    iunfold flagHalf
    iframe Hvar
    ipureintro
    rfl
  iintro Hr
  have box : packedBox ty = boxOwnership 1 (trackedOwn γ) := rfl
  isimp only [← box] at Hr
  isimp only [show call = Expr.app (refcellNew ty.size).toExpr [refcellGetMutClientCont.toExpr, r.toExpr] from rfl]
  iapply wp_refcell_new_call E L tid ty refcellGetMutClientCont r post $$ HLft HE Hpool HL Hr [Hflag]
  iintro %c Hpool HL Hcell
  iapply wp_get_mut_start E L tid γ c $$ HLft HE Hpool HL [Hflag] [Hcell]
  · iunfold flagHalf
    iexact Hflag
  · iexact Hcell

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
