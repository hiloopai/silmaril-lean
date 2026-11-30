module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.GetMut.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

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

attribute [local simp] closed_value_at fixed_value refcellGetMutWrite refcellGetMutBody
  productOffsetPath Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder
  Expr.subst Expr.substEach Binder.names Binder.name? List.filterMap

theorem bor_refcell_split (ty : PackedType GF) (α : Lft) (tid : NaInvPoolName) (base : Location)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName α (ownedCells base (refcellOwnership ty) tid) ={E}=∗
      bor G.atomicName G.intersectionName α (refcellCountAt base) ∗
      bor G.atomicName G.intersectionName α (ownedCells (base.shift 1) ty.own tid) := by
  let P := ownedCells base (refcellOwnership ty) tid
  let count := refcellCountAt (GF := GF) base
  let payload := ownedCells (base.shift 1) ty.own tid
  have split : P ⊣⊢ count ∗ payload := refcell_cells ty tid base
  iintro #HLft Hbor
  ihave Hparts := bor_iff α P iprop(count ∗ payload) $$ [] Hbor
  · inext
    iintro !>
    isplit
    · iintro H
      iapply split.mp $$ H
    · iintro H
      iapply split.mpr $$ H
  iunfold lftCtx at HLft
  iapply bor_sep G.atomicName G.intersectionName α count payload E hE $$ HLft Hparts

theorem refcell_payload_reborrow (ty : PackedType GF) (α β : Lft) (tid : NaInvPoolName)
    (base : Location) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ lft_incl G.atomicName α β -∗
      uniqOwnership β (refcellOwnership ty) tid [.lit (.loc base)] ={E}=∗
      uniqOwnership α ty.own tid [.lit (.loc (base.shift 1))] ∗
      (lft_dead G.atomicName α ={E}=∗ uniqOwnership β (refcellOwnership ty) tid [.lit (.loc base)]) := by
  iintro #HLft #Hincl Hcell
  iunfold uniqOwnership at Hcell
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  imod rebor G.atomicName G.intersectionName β α (ownedCells base (refcellOwnership ty) tid)
    E hE $$ Hctx Hincl Hcell with ⟨Hchild, Hback⟩
  imod bor_refcell_split ty α tid base E hE $$ HLft Hchild with ⟨_, Hpayload⟩
  imodintro
  iunfold uniqOwnership
  iframe Hpayload Hback

private theorem wp_refcell_get_mut_write (ty : PackedType GF) (α : Lft) (tid : NaInvPoolName)
    (k x : Value) (base : Location) (post : Value → IProp GF) :
    ⊢ uniqOwnership α ty.own tid [.lit (.loc (base.shift 1))] -∗
      boxOwnership 1 (uninitOwnership 1) tid [x] -∗
      (packedBox (packedUniqueRef α ty) tid [x] -∗ WP (Expr.app k.toExpr [x.toExpr]) {{ post }}) -∗
      WP (refcellGetMutWrite k.toExpr x.toExpr (.lit (.loc base))) {{ post }} := by
  iintro Href Hbox Hret
  cases x
  case' lit literal => cases literal
  case lit.loc l =>
    let x : Value := .lit (.loc l)
    let ptr : Value := .lit (.loc (base.shift 1))
    let rhs := productOffsetPath (.lit (.loc base)) 1
    let jump := Expr.app k.toExpr [x.toExpr]
    let next : Value → IProp GF := fun v => iprop(▷ WP (Expr.substBinder .anon v.toExpr jump) {{ post }})
    have bind : WP rhs {{ p, WP (Expr.write .na1 x.toExpr p.toExpr) {{ next }} }} ⊢
        WP (Expr.write .na1 x.toExpr rhs) {{ next }} :=
      wp_bind (EvContext.fill ([.writeR .na1 x] : Context))
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟨%vs, Hcells, Hsize⟩, Hfree⟩
    iapply fupd_wp
    iunfold uninitOwnership at Hsize
    imod Hsize with %size
    obtain ⟨old, rfl⟩ := List.length_eq_one_iff.mp size
    iunfold mapstoVec at Hcells
    icases Hcells with ⟨Hcell, _⟩
    imodintro
    isimp only [show refcellGetMutWrite k.toExpr (Value.lit (.loc l)).toExpr (.lit (.loc base)) =
      Expr.letIn .anon (.write .na1 x.toExpr rhs) jump from rfl]
    iapply wp_spawn_let .anon _ jump (by simp [jump])
    iapply bind
    ihave Hpath := wp_eval_path (GF := GF) ⊤ rhs ptr rfl
    iapply wp_wand $$ Hpath
    iintro %p %eq
    subst p
    isimp only [show x.toExpr = Expr.lit (.loc l) from rfl]
    ihave Hwrite := wp_write_na (GF := GF) ⊤ l old (toValue_toExpr ptr) $$ Hcell
    iapply wp_wand $$ Hwrite
    iintro %_ ⟨_, Hcell⟩
    iunfold next, Expr.substBinder
    inext
    isimp only [jump]
    iapply Hret
    have box : packedBox (packedUniqueRef α ty) = boxOwnership 1 (uniqOwnership α ty.own) := rfl
    isimp only [box, x, boxOwnership]
    isplitr [Hfree]
    · inext
      iexists [ptr]
      iunfold mapstoVec
      iframe Hcell Href
      itrivial
    · iapply later_intro $$ Hfree
  all_goals
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟩

variable [ElemG GF (constOF RefCellGhost)]

private theorem wp_refcell_get_mut_body (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ packedBox (packedUniqueRef α (refcellType ty)) tid [x] -∗
      (packedBox (packedUniqueRef α ty) tid [x] -∗ WP (Expr.app k.toExpr [x.toExpr]) {{ post }}) -∗
      WP (refcellGetMutBody k.toExpr x.toExpr) {{ post }} := by
  let own := uniqOwnership α (refcellOwnership ty)
  let tail := refcellGetMutWrite k.toExpr x.toExpr (.var "x'")
  have layout : packedBox (packedUniqueRef α (refcellType ty)) = boxOwnership 1 own := rfl
  have sized : OwnershipHasSize own 1 := owned_size (packedUniqueRef α (refcellType ty))
  iintro #HLft Hbox Hret
  isimp only [layout] at Hbox
  iunfold refcellGetMutBody
  iapply wp_load_single_box_then own sized tid x "x'" tail (by simp [tail]) post $$ Hbox [Hret]
  iintro %v Huniq Hbox
  isimp only [own] at Huniq
  cases v
  case' lit literal => cases literal
  case lit.loc base =>
    have inst : tail.subst "x'" (Value.lit (.loc base)).toExpr =
        refcellGetMutWrite k.toExpr x.toExpr (.lit (.loc base)) := by
      simp [tail, show (Value.lit (.loc base)).toExpr = Expr.lit (.loc base) from rfl]
    isimp only [inst]
    iapply fupd_wp
    iunfold uniqOwnership at Huniq
    imod bor_refcell_split ty α tid base ⊤ CoPset.subseteq_top $$ HLft Huniq with ⟨_, Hpayload⟩
    imodintro
    iapply wp_refcell_get_mut_write ty α tid k x base post $$ [Hpayload] Hbox Hret
    iunfold uniqOwnership
    iexact Hpayload
  all_goals
    iunfold uniqOwnership at Huniq
    icases Huniq with ⟨⟩

omit [ElemG GF (constOF RefCellGhost)] in
private theorem get_mut_subst (k x : Value) :
    (refcellGetMutBody (.var "return") (.var "x")).substValues
      [.anon, .named "return", .named "x"] [refcellGetMut, k, x] =
        some (refcellGetMutBody k.toExpr x.toExpr) := by
  simp [Expr.substValues, Expr.substList]

theorem wp_refcell_get_mut_call (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ packedBox (packedUniqueRef α (refcellType ty)) tid [x] -∗
      (packedBox (packedUniqueRef α ty) tid [x] -∗ WP (Expr.app k.toExpr [x.toExpr]) {{ post }}) -∗
      WP (Expr.app refcellGetMut.toExpr [k.toExpr, x.toExpr]) {{ post }} := by
  have beta : (▷ WP (refcellGetMutBody k.toExpr x.toExpr) {{ post }}) ⊢
      WP (Expr.app refcellGetMut.toExpr [k.toExpr, x.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "return", .named "x"] _ refcellGetMut.closed [k, x] (get_mut_subst k x) post
  iintro HLft Hbox Hret
  iapply beta
  inext
  iapply wp_refcell_get_mut_body α ty tid k x post $$ HLft Hbox Hret

theorem refcell_get_mut_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refcellGetMut (refcellGetMutType ty wf).own := by
  let fp := refcellGetMutParams ty wf
  let params := Vector.singleton (.named "x" : Binder)
  let body := refcellGetMutBody (.var "return") (.var "x")
  have closed : body.Closed (Binder.names (.anon :: .named "return" :: params.toList)) :=
    refcellGetMut.closed
  have checked (α κ : Lft) (k : Value) (args : Vector Value 1) :
      ⊢ typedBody ((fp α).external κ) [(κ, [])] [returnCont κ k (packedBox (fp α).result)]
        (functionInputs (fp α) args) (functionBody .anon (.named "return") params body closed k args) := by
    let x := args[0]
    have single : args = Vector.singleton x := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have values := congrArg Vector.toList single
    let source := packedBox (packedUniqueRef α (refcellType ty))
    let target := packedBox (packedUniqueRef α ty)
    have input : functionInputs (fp α) args = [.hasty x.toExpr source] := by
      unfold functionInputs
      rw [values]
      rfl
    have reduced : functionBody .anon (.named "return") params body closed k args =
        refcellGetMutBody k.toExpr x.toExpr := by
      unfold functionBody
      rw [values]
      exact congrArg (fun e : Option Expr => e.getD body) (get_mut_subst k x)
    let E := (fp α).external κ
    let ret := returnCont (GF := GF) κ k target
    rw [reduced, input]
    change ⊢ typedBody E [(κ, [])] [ret] [.hasty x.toExpr source] (refcellGetMutBody k.toExpr x.toExpr)
    iunfold typedBody
    iintro %tid #HLft #HE Hpool HL HK Hx
    ihave Hx := (type_ctx_value tid x source).mp $$ Hx
    iapply wp_refcell_get_mut_body α ty tid k x (fun _ => iprop(True)) $$ HLft Hx [Hpool HL HK]
    iintro Hresult
    have jump : ⊢ typedBody E [(κ, [])] [ret] [.hasty x.toExpr target] (.app k.toExpr [x.toExpr]) :=
      typed_body_jump E [ret] ret (Vector.singleton x) List.mem_cons_self
    ihave Hjump := jump
    iunfold typedBody at Hjump
    iapply Hjump $$ %tid HLft HE Hpool HL HK [Hresult]
    iapply (type_ctx_value tid x target).mpr $$ Hresult
  intro E L
  iunfold typedInstruction
  iintro %tid _ _ Hpool HL _
  iapply wp_value (show Language.IntoVal refcellGetMut.toExpr refcellGetMut from ⟨rfl⟩)
  iframe Hpool HL
  iapply (type_ctx_value tid refcellGetMut (refcellGetMutType ty wf).own).mpr
  have own : (refcellGetMutType ty wf).own = functionOwnership fp := rfl
  isimp only [own]
  have typed := function_value_own fp .anon (.named "return") params body closed checked tid
  change ⊢ functionOwnership fp tid [refcellGetMut] at typed
  iapply typed

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
