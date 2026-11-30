module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Acquire.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Acquire
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Conditional.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Drop.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Cell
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

attribute [local simp] closed_value_at fixed_value
  optionDropNone optionDropGuard optionDropCopy optionDropSome optionDropCase
  optionWithGuard optionCopyGuard optionSomeGuard optionCaseGuard
  sumPayloadPath memcpyExpr deleteExpr newExpr
  Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder Expr.subst Expr.substEach
  Binder.names Binder.name? List.filterMap

omit [ElemG GF (constOF RefCellGhost)] in
private theorem option_layout (guard : PackedType GF) (width : guard.size = 2) (tid : NaInvPoolName)
    (vs : List Value) :
    (packedSum [packedUnit, guard]).own tid vs ⊢
      (∃ pad : List Value, ⌜vs = .lit (.int 0) :: pad ∧ pad.length = 2⌝) ∨
      (∃ fields : List Value, ⌜vs = .lit (.int 1) :: fields ∧ fields.length = 2⌝ ∗
        guard.own tid fields) := by
  let variants := [packedUnit, guard]
  have lenSum : 1 + sumPayloadSize variants = 3 := by
    simp [variants, sumPayloadSize, show (packedUnit (GF := GF)).size = 0 from rfl, width]
  change sumOwnership variants tid vs ⊢ _
  iunfold sumOwnership
  iintro ⟨%i, Hown⟩
  cases i with
  | zero =>
    have lookup : variants[0]? = some packedUnit := rfl
    isimp only [lookup] at Hown
    icases Hown with ⟨%payload, %pad, %eq, %len, Hunit⟩
    isimp only [show (packedUnit (GF := GF)).own = unitOwnership from rfl, unitOwnership] at Hunit
    icases Hunit with %empty
    subst payload
    subst vs
    ileft
    iexists pad
    ipureintro
    rw [lenSum] at len
    change (Value.lit (.int 0) :: [] ++ pad).length = 3 at len
    exact ⟨rfl, by simpa using len⟩
  | succ i =>
    cases i with
    | zero =>
      have lookup : variants[1]? = some guard := rfl
      isimp only [lookup] at Hown
      icases Hown with ⟨%payload, %pad, %eq, %len, Hguard⟩
      have sized := owned_size guard tid payload
      icases persistent_entails_right sized $$ Hguard with ⟨%payloadLen, Hguard⟩
      subst vs
      rw [width] at payloadLen
      rw [lenSum] at len
      change (Value.lit (.int 1) :: payload ++ pad).length = 3 at len
      simp only [List.length_cons, List.length_append] at len
      have empty : pad = [] := List.length_eq_zero_iff.mp (by omega)
      subst pad
      iright
      iexists payload
      iframe Hguard
      ipureintro
      exact ⟨by simp, payloadLen⟩
    | succ i =>
      have lookup : variants[i.succ.succ]? = none := rfl
      isimp only [lookup] at Hown
      icases Hown with ⟨⟩

omit [ElemG GF (constOF RefCellGhost)] in
private theorem wp_read_option_tag (l : Location) (tag : Int) (tail : List Value)
    (branches : List Expr) (branch : Expr) (nonneg : 0 ≤ tag)
    (lookup : branches[tag.toNat]? = some branch) (post : Value → IProp GF) :
    ⊢ ▷ mapstoVec l 1 (.lit (.int tag) :: tail) -∗
      ▷ (mapstoVec l 1 (.lit (.int tag) :: tail) -∗ WP branch {{ post }}) -∗
      WP (Expr.case (.read .na1 (.lit (.loc l))) branches) {{ post }} := by
  let read := Expr.read .na1 (.lit (.loc l))
  have bind : WP read {{ v, WP (Expr.case v.toExpr branches) {{ post }} }} ⊢
      WP (Expr.case read branches) {{ post }} :=
    wp_bind (EvContext.fill ([.case branches] : Context))
  iintro Hcells Hnext
  have unfoldVec : mapstoVec (GF := GF) l 1 (.lit (.int tag) :: tail) =
      iprop(mapsto l 1 (.lit (.int tag)) ∗ mapstoVec (l.shift 1) 1 tail) := rfl
  isimp only [unfoldVec] at Hcells
  icases later_sep.mp $$ Hcells with ⟨Htag, Htail⟩
  iapply bind
  ihave Hread := wp_read_na ⊤ l 1 (.lit (.int tag)) $$ Htag
  iapply wp_wand $$ Hread
  iintro %w ⟨%eq, Htag⟩
  subst w
  isimp only [Value.toExpr]
  iapply wp_case_literal nonneg lookup post
  inext
  iapply Hnext
  isimp only [unfoldVec]
  iframe Htag Htail

omit [ElemG GF (constOF RefCellGhost)] in
private theorem wp_option_some_guard (α : Lft) (variant : PackedType GF) (width : variant.size = 2)
    (tid : NaInvPoolName)
    (l : Location) (fields : List Value) (sized : fields.length = 2)
    (onGuard : Option Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      mapstoVec l 1 (.lit (.int 1) :: fields) -∗ freeable l 1 3 -∗
      variant.own tid fields -∗
      (∀ g : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox variant tid [g] -∗ WP (optionGuardCall onGuard g.toExpr) {{ post }}) -∗
      WP (optionSomeGuard onGuard (.lit (.loc l))) {{ post }} := by
  let L : LocalCtx := [(α, [])]
  let option : Value := .lit (.loc l)
  let src := Expr.lit (.loc (l.shift 1))
  let after := Expr.letIn (.named "payload") (sumPayloadPath option.toExpr)
    (optionCopyGuard onGuard option.toExpr (.var "r") (.var "payload"))
  have afterClosed : after.Closed ["r"] := by cases onGuard <;> simp [after, optionGuardCall]
  have addr : option.toExpr = .lit (.loc l) := rfl
  iintro #HLft Hpool HL Hcells Hfree Hloan Hnext
  ihave #HE : externalCtx (GF := GF) [] $$ []
  · iunfold externalCtx
    itrivial
  have cells : mapstoVec (GF := GF) l 1 (.lit (.int 1) :: fields) =
      iprop(mapsto l 1 (.lit (.int 1)) ∗ mapstoVec (l.shift 1) 1 fields) := rfl
  isimp only [cells] at Hcells
  icases Hcells with ⟨Htag, Hsrc⟩
  isimp only [show optionSomeGuard onGuard (.lit (.loc l)) = .letIn (.named "r") (newExpr 2) after from rfl]
  iapply wp_new_then [] L tid 2 after afterClosed post $$ HLft HE Hpool HL [Htag Hsrc Hfree Hloan Hnext]
  iintro %g Hpool HL Hbox
  cases g
  case' lit literal => cases literal
  case lit.loc guard =>
    let gv : Value := .lit (.loc guard)
    let copy := optionCopyGuard onGuard option.toExpr gv.toExpr (.var "payload")
    let finish := optionWithGuard onGuard option.toExpr gv.toExpr
    have copyClosed : copy.Closed ["payload"] := by cases onGuard <;> simp [copy, optionGuardCall]
    have finishClosed : finish.Closed [] := by cases onGuard <;> simp [finish, optionGuardCall]
    have inst : after.subst "r" gv.toExpr =
        .letIn (.named "payload") (sumPayloadPath option.toExpr) copy := by cases onGuard <;> simp [after, copy, optionGuardCall]
    isimp only [show (Value.lit (.loc guard)).toExpr = gv.toExpr from rfl, inst]
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟨%old, Hdst, Hlen⟩, HdstFree⟩
    iapply fupd_wp
    iunfold uninitOwnership at Hlen
    imod Hlen with %oldLen
    imod Hdst with Hdst
    imodintro
    iapply wp_spawn_let (.named "payload") _ copy copyClosed
    ihave Hpath := wp_eval_path (GF := GF) ⊤ (sumPayloadPath option.toExpr)
      (.lit (.loc (l.shift 1))) rfl
    iapply wp_wand $$ Hpath
    iintro %pv %peq
    subst pv
    inext
    have reduced : Expr.substBinder (.named "payload") (Value.lit (.loc (l.shift 1))).toExpr copy =
        .letIn .anon (memcpyExpr (.lit (.loc guard)) (.lit (.int 2)) src) finish := by
      have a : (Value.lit (.loc (l.shift 1))).toExpr = src := rfl
      have b : gv.toExpr = .lit (.loc guard) := rfl
      cases onGuard <;> simp [copy, finish, a, b, src, optionGuardCall]
    isimp only [reduced, src]
    iapply wp_copy_then 2 guard (l.shift 1) 1 old fields oldLen sized
      finish finishClosed post $$ Hdst Hsrc [Htag Hloan HdstFree Hfree Hpool HL Hnext]
    iintro Hdst Hsrc
    let drop := optionGuardCall onGuard gv.toExpr
    have dropClosed : drop.Closed [] := by cases onGuard <;> simp [drop, optionGuardCall]
    isimp only [show finish = .letIn .anon (deleteExpr 3 option.toExpr) drop from rfl]
    iapply wp_delete_then [] L tid 3 (uninitOwnership 3) (uninit_ownership_has_size 3)
      option drop dropClosed post $$ HLft HE Hpool HL [Htag Hsrc Hfree] [Hdst HdstFree Hloan Hnext]
    · isimp only [option, boxOwnership]
      isplitr [Hfree]
      · inext
        iexists (.lit (.int 1) :: fields)
        isimp only [cells]
        iframe Htag Hsrc
        iunfold uninitOwnership
        ipureintro
        simp [sized]
      · iapply later_intro $$ Hfree
    iintro Hpool HL
    isimp only [drop]
    iapply Hnext $$ %gv Hpool HL [Hdst HdstFree Hloan]
    have guardBox : packedBox variant = boxOwnership 2 variant.own := by
      unfold packedBox
      rw [width]
    isimp only [guardBox, gv, boxOwnership]
    isplitr [HdstFree]
    · inext
      iexists fields
      iframe Hdst Hloan
    · iapply later_intro $$ HdstFree
  all_goals
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟩

omit [ElemG GF (constOF RefCellGhost)] in
theorem wp_option_case_sized_guard (α : Lft) (variant : PackedType GF) (width : variant.size = 2)
    (tid : NaInvPoolName) (r : Value)
    (onGuard : Option Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      packedBox (packedSum [packedUnit, variant]) tid [r] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗ post (.lit (.int 0))) -∗
      (∀ g : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox variant tid [g] -∗ WP (optionGuardCall onGuard g.toExpr) {{ post }}) -∗
      WP (optionCaseGuard onGuard r.toExpr) {{ post }} := by
  let L : LocalCtx := [(α, [])]
  iintro #HLft Hpool HL Hbox HnonePost Hnext
  let opt := packedSum [packedUnit, variant]
  have optWidth : opt.size = 3 := by
    change 1 + sumPayloadSize [packedUnit, variant] = 3
    simp [sumPayloadSize, show (packedUnit (GF := GF)).size = 0 from rfl, width]
  have box : packedBox (packedSum [packedUnit, variant]) = boxOwnership 3 opt.own := by
    change boxOwnership opt.size opt.own = _
    rw [optWidth]
  isimp only [box] at Hbox
  cases r
  case' lit literal => cases literal
  case lit.loc l =>
    let rv : Value := .lit (.loc l)
    let addr := Expr.lit (.loc l)
    let branches := [optionDropNone addr, optionSomeGuard onGuard addr]
    have code : optionCaseGuard onGuard (Value.lit (.loc l)).toExpr = .case (.read .na1 addr) branches := rfl
    isimp only [code]
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟨%vs, Hcells, Hown⟩, Hfree⟩
    ihave Hlayout := later_mono (option_layout variant width tid vs) $$ Hown
    icases Hlayout with (Hnone | Hsome)
    · icases Hnone with ⟨%pad, Hfacts⟩
      iapply fupd_wp
      imod Hfacts with %facts
      obtain ⟨eq, len⟩ := facts
      subst vs
      imodintro
      iapply wp_read_option_tag l 0 pad branches (optionDropNone addr) (by decide) rfl post $$
        Hcells [Hfree Hpool HL HnonePost]
      inext
      iintro Hcells
      ihave #HE : externalCtx (GF := GF) [] $$ []
      · iunfold externalCtx
        itrivial
      have branch : optionDropNone addr = .letIn .anon (deleteExpr 3 rv.toExpr) (.lit (.int 0)) := rfl
      isimp only [branch]
      iapply wp_delete_then [] L tid 3 (uninitOwnership 3) (uninit_ownership_has_size 3)
        rv (.lit (.int 0)) rfl post $$ HLft HE Hpool HL [Hcells Hfree] [HnonePost]
      · iunfold rv, boxOwnership
        isplitr [Hfree]
        · inext
          iexists (.lit (.int 0) :: pad)
          iframe Hcells
          iunfold uninitOwnership
          ipureintro
          simp [len]
        · iapply later_intro $$ Hfree
      iintro Hpool HL
      iapply wp_value (show Language.IntoVal (.lit (.int 0) : Expr) (.lit (.int 0)) from ⟨rfl⟩)
      iapply HnonePost $$ Hpool HL
    · icases Hsome with ⟨%fields, Hfacts, Hloan⟩
      iapply fupd_wp
      imod Hfacts with %facts
      obtain ⟨eq, len⟩ := facts
      subst vs
      imodintro
      iapply wp_read_option_tag l 1 fields branches (optionSomeGuard onGuard addr) (by decide) rfl post $$
        Hcells [Hfree Hloan Hpool HL Hnext]
      inext
      iintro Hcells
      iapply wp_option_some_guard α variant width tid l fields len onGuard post $$ HLft Hpool HL Hcells Hfree Hloan Hnext
  all_goals
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟩

theorem wp_option_case_guard (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName) (r : Value)
    (onGuard : Option Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      packedBox (refmutOption α ty) tid [r] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗ post (.lit (.int 0))) -∗
      (∀ g : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox (refmutType α ty) tid [g] -∗ WP (optionGuardCall onGuard g.toExpr) {{ post }}) -∗
      WP (optionCaseGuard onGuard r.toExpr) {{ post }} :=
  wp_option_case_sized_guard α (refmutType α ty) rfl tid r onGuard post

theorem wp_refcell_acquire_case_drop (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName) (x : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      packedBox (sharedRef α (refcellType ty)) tid [x] -∗
      WP (refcellAcquireCaseDrop x) {{ _v, ⌜True⌝ }} := by
  iintro #HLft Hpool HL Hbox
  iunfold refcellAcquireCaseDrop
  iapply wp_refcell_acquire_call α ty tid optionDropCont x $$ HLft Hpool HL Hbox []
  iintro %r Hpool HL Hbox
  let body := optionDropCase (.var "option")
  let post : Value → IProp GF := fun _ => iprop(⌜True⌝)
  have closed : body.Closed (Binder.names [.anon, .named "option"]) := optionDropCont.closed
  have subst : body.substValues [.anon, .named "option"] [optionDropCont, r] =
      some (optionDropCase r.toExpr) := by simp [body, optionGuardCall, Expr.substValues, Expr.substList]
  have inspect : (▷ WP (optionDropCase r.toExpr) {{ post }}) ⊢
      WP (Expr.app optionDropCont.toExpr [r.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "option"] body closed [r] subst post
  iapply inspect
  inext
  iunfold optionDropCase
  iapply wp_option_case_guard α ty tid r none post $$ HLft Hpool HL Hbox [] []
  · iintro _ _
    itrivial
  iintro %g Hpool HL Hguard
  iunfold optionGuardCall
  iapply wp_refmut_drop_call α ty tid optionDropDone g post $$ HLft Hpool HL Hguard []
  iintro %u _ _ _
  have done : (▷ WP (Expr.lit (.int 1)) {{ post }}) ⊢
      WP (Expr.app optionDropDone.toExpr [u.toExpr]) {{ post }} :=
    wp_rec_values .anon [.anon] (.lit (.int 1)) rfl [u] rfl post
  iapply done
  inext
  iapply wp_value (show Language.IntoVal (.lit (.int 1) : Expr) (.lit (.int 1)) from ⟨rfl⟩)
  itrivial

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
