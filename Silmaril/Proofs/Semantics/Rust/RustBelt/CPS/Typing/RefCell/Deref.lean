module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.DerefRead
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Cell Shared UniqueRef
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

attribute [local simp] closed_value_at fixed_value
  refDerefReturn refDerefStore refDerefAlloc refDerefLoad refDerefBody deleteExpr newExpr
  Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder Expr.subst Expr.substEach
  Binder.names Binder.name? List.filterMap

theorem wp_store_single_box_then (own : Ownership GF) (tid : NaInvPoolName)
    (p r : Value) (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ boxOwnership 1 (uninitOwnership 1) tid [r] -∗ own tid [p] -∗
      (boxOwnership 1 own tid [r] -∗ WP tail {{ post }}) -∗
      WP (Expr.letIn .anon (.write .na1 r.toExpr p.toExpr) tail) {{ post }} := by
  iintro Hbox Hptr Hnext
  cases r
  case' lit literal => cases literal
  case lit.loc r =>
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟨%vs, Hcells, Hlen⟩, Hfree⟩
    iapply fupd_wp
    iunfold uninitOwnership at Hlen
    imod Hlen with %len
    obtain ⟨old, rfl⟩ := List.length_eq_one_iff.mp len
    iunfold mapstoVec at Hcells
    icases Hcells with ⟨Hcell, _⟩
    imodintro
    iapply wp_spawn_let .anon _ tail closed
    isimp only [show (Value.lit (.loc r)).toExpr = Expr.lit (.loc r) from rfl]
    ihave Hwrite := wp_write_na ⊤ r old (toValue_toExpr p) $$ Hcell
    iapply wp_wand $$ Hwrite
    iintro %_ ⟨_, Hcell⟩
    inext
    iunfold Expr.substBinder
    iapply Hnext
    iunfold boxOwnership
    isplitr [Hfree]
    · inext
      iexists [p]
      iunfold mapstoVec
      iframe Hcell Hptr
      itrivial
    · iapply later_intro $$ Hfree
  all_goals
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟩

private theorem wp_deref_box_result (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (target : Ownership GF) (k x p : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      boxOwnership 1 (uninitOwnership 1) tid [x] -∗ target tid [p] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        boxOwnership 1 target tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (refDerefAlloc k.toExpr x.toExpr p.toExpr) {{ post }} := by
  let tail := refDerefStore k.toExpr x.toExpr p.toExpr (.var "r")
  have closed : tail.Closed ["r"] := by simp [tail]
  iintro #HLft #HE Hpool HL Hspent Hptr Hret
  iunfold refDerefAlloc
  iapply wp_new_then E L tid 1 tail closed post $$ HLft HE Hpool HL [Hspent Hptr Hret]
  iintro %r Hpool HL Hbox
  let cleanup := refDerefReturn k.toExpr x.toExpr r.toExpr
  have inst : tail.subst "r" r.toExpr =
      .letIn .anon (.write .na1 r.toExpr p.toExpr) cleanup := by simp [tail, cleanup]
  isimp only [inst]
  iapply wp_store_single_box_then target tid p r cleanup (by simp [cleanup]) post $$
    Hbox Hptr [Hpool HL Hspent Hret]
  iintro Hresult
  let jump := Expr.app k.toExpr [r.toExpr]
  isimp only [show cleanup = .letIn .anon (deleteExpr 1 x.toExpr) jump from rfl]
  iapply wp_delete_then E L tid 1 (uninitOwnership 1) (uninit_ownership_has_size 1)
    x jump (by simp [jump]) post $$ HLft HE Hpool HL Hspent [Hresult Hret]
  iintro Hpool HL
  iapply Hret $$ %r Hpool HL Hresult

private theorem wp_deref_body (E : ExternalCtx) (L : LocalCtx) (α β : Lft)
    (source target : PackedType GF) (srcSize : source.size = 1) (dstSize : target.size = 1)
    (shape : ∀ tid v, source.own tid [v] ⊢ ⌜∃ l : Location, v = .lit (.loc l)⌝)
    (read : ∀ tid l q, ⊢ lftCtx -∗ lft_incl G.atomicName α β -∗
      source.own tid [.lit (.loc l)] -∗ lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid ⊤ -∗
      WP (Expr.read .na1 (.lit (.loc l))) {{ v,
        target.own tid [v] ∗ lft_tok G.atomicName q α ∗ NonAtomicInvariant.own tid ⊤ }})
    (alive : LocalLifetimeAlive (GF := GF) E L α) (tid : NaInvPoolName)
    (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ lft_incl G.atomicName α β -∗
      NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox source tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        packedBox target tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (refDerefBody k.toExpr x.toExpr) {{ post }} := by
  let tail := refDerefLoad k.toExpr x.toExpr (.var "x'")
  have sized : OwnershipHasSize source.own 1 := srcSize ▸ owned_size source
  have inputBox : packedBox source = boxOwnership 1 source.own := by simp [packedBox, srcSize]
  have outputBox : packedBox target = boxOwnership 1 target.own := by simp [packedBox, dstSize]
  isimp only [inputBox, outputBox]
  iintro #HLft #HE #Hincl Hpool HL Hbox Hret
  iunfold refDerefBody
  iapply wp_load_single_box_then source.own sized tid x "x'" tail (by simp [tail]) post $$
    Hbox [Hpool HL Hret]
  iintro %v Hsource Hspent
  icases persistent_entails_right (shape tid v) $$ Hsource with ⟨%layout, Hsource⟩
  obtain ⟨l, rfl⟩ := layout
  let alloc := refDerefAlloc k.toExpr x.toExpr (.var "r'")
  have inst : tail.subst "x'" (Value.lit (.loc l)).toExpr =
      .letIn (.named "r'") (.read .na1 (.lit (.loc l))) alloc := by simp [tail, alloc, show (Value.lit (.loc l)).toExpr = Expr.lit (.loc l) from rfl]
  isimp only [inst]
  iapply fupd_wp
  isimp only [← local_ctx_at_one L] at HL
  imod alive ⊤ 1 CoPset.subseteq_top $$ HE HL with ⟨%q, Htok, Hrestore⟩
  imodintro
  iapply wp_spawn_let (.named "r'") _ alloc (by simp [alloc])
  ihave Hread := read tid l q $$ HLft Hincl Hsource Htok Hpool
  iapply wp_wand $$ Hread
  iintro %p ⟨Htarget, Htok, Hpool⟩
  inext
  have instAlloc : Expr.substBinder (.named "r'") p.toExpr alloc =
      refDerefAlloc k.toExpr x.toExpr p.toExpr := by simp [alloc]
  isimp only [instAlloc]
  iapply fupd_wp
  imod Hrestore $$ Htok with HL
  isimp only [local_ctx_at_one L] at HL
  imodintro
  iapply wp_deref_box_result E L tid target.own k x p post $$ HLft HE Hpool HL Hspent Htarget Hret

private theorem shr_shape (α : Lft) (guard : PackedType GF) (tid : NaInvPoolName) (v : Value) :
    (sharedRef α guard).own tid [v] ⊢ ⌜∃ l : Location, v = .lit (.loc l)⌝ := by
  change shrOwnership (guard.shared α) tid [v] ⊢ _
  cases v
  case' lit literal => cases literal
  case lit.loc l => exact pure_intro ⟨l, rfl⟩
  all_goals exact false_elim

private theorem uniq_shape (α : Lft) (guard : PackedType GF) (tid : NaInvPoolName) (v : Value) :
    (packedUniqueRef α guard).own tid [v] ⊢ ⌜∃ l : Location, v = .lit (.loc l)⌝ := by
  change uniqOwnership α guard.own tid [v] ⊢ _
  cases v
  case' lit literal => cases literal
  case lit.loc l => exact pure_intro ⟨l, rfl⟩
  all_goals exact false_elim

private theorem deref_body_subst (k x : Value) :
    (refDerefBody (.var "return") (.var "x")).substValues
      [.anon, .named "return", .named "x"] [refDeref, k, x] =
        some (refDerefBody k.toExpr x.toExpr) := by
  simp [Expr.substValues, Expr.substList]

private theorem external_incl (E : ExternalCtx) (α β : Lft) (mem : (α, β) ∈ E) :
    externalCtx E ⊢ lft_incl (GF := GF) G.atomicName α β := by
  induction E with
  | nil => exact (List.not_mem_nil mem).elim
  | cons entry rest ih =>
    obtain ⟨a, b⟩ := entry
    change iprop(lifetimeIncl a b ∗ externalCtx rest) ⊢ _
    iintro ⟨Hentry, Hrest⟩
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      isimp only [show lifetimeIncl (GF := GF) α β = lft_incl G.atomicName α β from rfl] at Hentry
      iexact Hentry
    · iapply ih tail $$ Hrest


variable [ElemG GF (constOF RefCellGhost)]

theorem wp_ref_deref_call (E : ExternalCtx) (L : LocalCtx) (α β : Lft)
    (ty : PackedType GF) (alive : LocalLifetimeAlive (GF := GF) E L α) (tid : NaInvPoolName)
    (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ lft_incl G.atomicName α β -∗
      NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (sharedRef α (refType β ty)) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        packedBox (sharedRef α ty) tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app refDeref.toExpr [k.toExpr, x.toExpr]) {{ post }} := by
  have beta : (▷ WP (refDerefBody k.toExpr x.toExpr) {{ post }}) ⊢
      WP (Expr.app refDeref.toExpr [k.toExpr, x.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "return", .named "x"] _ refDeref.closed [k, x] (deref_body_subst k x) post
  iintro #HLft #HE #Hincl Hpool HL Hbox Hret
  iapply beta
  inext
  iapply wp_deref_body E L α β (sharedRef α (refType β ty)) (sharedRef α ty)
    rfl rfl (shr_shape α (refType β ty)) (fun tid l q => wp_ref_deref_read α β ty tid l q ⊤)
    alive tid k x post $$ HLft HE Hincl Hpool HL Hbox Hret

theorem wp_refmut_derefmut_call (E : ExternalCtx) (L : LocalCtx) (α β : Lft)
    (ty : PackedType GF) (alive : LocalLifetimeAlive (GF := GF) E L α) (tid : NaInvPoolName)
    (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ lft_incl G.atomicName α β -∗
      NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (packedUniqueRef α (refmutType β ty)) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        packedBox (packedUniqueRef α ty) tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app refmutDerefMut.toExpr [k.toExpr, x.toExpr]) {{ post }} := by
  have beta : (▷ WP (refDerefBody k.toExpr x.toExpr) {{ post }}) ⊢
      WP (Expr.app refmutDerefMut.toExpr [k.toExpr, x.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "return", .named "x"] _ refDeref.closed [k, x] (deref_body_subst k x) post
  iintro #HLft #HE #Hincl Hpool HL Hbox Hret
  iapply beta
  inext
  iapply wp_deref_body E L α β (packedUniqueRef α (refmutType β ty)) (packedUniqueRef α ty)
    rfl rfl (uniq_shape α (refmutType β ty)) (fun tid l q => wp_refmut_derefmut_read α β ty tid l q ⊤)
    alive tid k x post $$ HLft HE Hincl Hpool HL Hbox Hret

omit [ElemG GF (constOF RefCellGhost)] in
private theorem deref_type
    (source target : Lft → Lft → PackedType GF)
    (src : ∀ α β, TyWf (source α β)) (dst : ∀ α β, TyWf (target α β))
    (srcSize : ∀ α β, (source α β).size = 1) (dstSize : ∀ α β, (target α β).size = 1)
    (shape : ∀ α β tid v, (source α β).own tid [v] ⊢ ⌜∃ l : Location, v = .lit (.loc l)⌝)
    (read : ∀ α β tid l q, ⊢ lftCtx -∗ lft_incl G.atomicName α β -∗
      (source α β).own tid [.lit (.loc l)] -∗ lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid ⊤ -∗
      WP (Expr.read .na1 (.lit (.loc l))) {{ v,
        (target α β).own tid [v] ∗ lft_tok G.atomicName q α ∗ NonAtomicInvariant.own tid ⊤ }})
    (live : ∀ α β κ, (κ, α) ∈ (cellUnaryParams (source α β) (target α β) (src α β) (dst α β)).external κ)
    (incl : ∀ α β κ, (α, β) ∈ (cellUnaryParams (source α β) (target α β) (src α β) (dst α β)).external κ) :
    TypedVal refDeref (functionOwnership (fun (α, β) =>
      cellUnaryParams (source α β) (target α β) (src α β) (dst α β))) := by
  let fp : Lft × Lft → FunctionParams GF 1 := fun (α, β) =>
    cellUnaryParams (source α β) (target α β) (src α β) (dst α β)
  let params := Vector.singleton (.named "x" : Binder)
  let body := refDerefBody (.var "return") (.var "x")
  have closed : body.Closed (Binder.names (.anon :: .named "return" :: params.toList)) := refDeref.closed
  have checked (ab : Lft × Lft) (κ : Lft) (k : Value) (args : Vector Value 1) :
      ⊢ typedBody ((fp ab).external κ) [(κ, [])] [returnCont κ k (packedBox (fp ab).result)]
        (functionInputs (fp ab) args) (functionBody .anon (.named "return") params body closed k args) := by
    obtain ⟨α, β⟩ := ab
    let x := args[0]
    have single : args = Vector.singleton x := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have values := congrArg Vector.toList single
    have inputs : functionInputs (fp (α, β)) args = [.hasty x.toExpr (packedBox (source α β))] := by
      unfold functionInputs
      rw [values]
      rfl
    have reduced : functionBody .anon (.named "return") params body closed k args =
        refDerefBody k.toExpr x.toExpr := by
      unfold functionBody
      rw [values]
      exact congrArg (fun e : Option Expr => e.getD body) (deref_body_subst k x)
    let E := (fp (α, β)).external κ
    let ret := returnCont (GF := GF) κ k (packedBox (target α β))
    rw [reduced, inputs]
    change ⊢ typedBody E [(κ, [])] [ret] [.hasty x.toExpr (packedBox (source α β))]
      (refDerefBody k.toExpr x.toExpr)
    iunfold typedBody
    iintro %tid #HLft #HE Hpool HL HK Hx
    ihave Hx := (type_ctx_value tid x (packedBox (source α β))).mp $$ Hx
    ihave #Hincl := external_incl E α β (incl α β κ) $$ HE
    iapply wp_deref_body E [(κ, [])] α β (source α β) (target α β) (srcSize α β) (dstSize α β)
      (shape α β) (read α β) (cell_alive_of_external E α κ (live α β κ))
      tid k x (fun _ => iprop(True)) $$ HLft HE Hincl Hpool HL Hx [HK]
    iintro %r Hpool HL Hr
    have jump : ⊢ typedBody E [(κ, [])] [ret] [.hasty r.toExpr (packedBox (target α β))]
        (.app k.toExpr [r.toExpr]) :=
      typed_body_jump E [ret] ret (Vector.singleton r) List.mem_cons_self
    ihave Hjump := jump
    iunfold typedBody at Hjump
    iapply Hjump $$ %tid HLft HE Hpool HL HK [Hr]
    iapply (type_ctx_value tid r (packedBox (target α β))).mpr $$ Hr
  intro E L
  iunfold typedInstruction
  iintro %tid _ _ Hpool HL _
  iapply wp_value (show Language.IntoVal refDeref.toExpr refDeref from ⟨rfl⟩)
  iframe Hpool HL
  iapply (type_ctx_value tid refDeref (functionOwnership fp)).mpr
  have typed := function_value_own fp .anon (.named "return") params body closed checked tid
  change ⊢ functionOwnership fp tid [refDeref] at typed
  iapply typed

theorem ref_deref_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refDeref (functionOwnership (refDerefParams ty wf)) := by
  apply deref_type (fun α β => sharedRef α (refType β ty)) (fun α _ => sharedRef α ty)
    (fun α β => sharedRefWf α _ (refWf β ty wf)) (fun α _ => sharedRefWf α ty wf)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun α β => shr_shape α (refType β ty))
    (fun α β tid l q => wp_ref_deref_read α β ty tid l q ⊤)
  all_goals simp [cellUnaryParams, sharedRefWf, refWf, ty_outlives_E]

theorem refmut_deref_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refmutDeref (functionOwnership (refmutDerefParams ty wf)) := by
  apply deref_type (fun α β => sharedRef α (refmutType β ty)) (fun α _ => sharedRef α ty)
    (fun α β => sharedRefWf α _ (refmutWf β ty wf)) (fun α _ => sharedRefWf α ty wf)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun α β => shr_shape α (refmutType β ty))
    (fun α β tid l q => wp_refmut_deref_read α β ty tid l q ⊤)
  all_goals simp [cellUnaryParams, sharedRefWf, refmutWf, ty_outlives_E]

theorem refmut_derefmut_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refmutDerefMut (functionOwnership (refmutDerefMutParams ty wf)) := by
  apply deref_type (fun α β => packedUniqueRef α (refmutType β ty)) (fun α _ => packedUniqueRef α ty)
    (fun α β => cellUniqueRefWf α _ (refmutWf β ty wf)) (fun α _ => cellUniqueRefWf α ty wf)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun α β => uniq_shape α (refmutType β ty))
    (fun α β tid l q => wp_refmut_derefmut_read α β ty tid l q ⊤)
  all_goals simp [cellUnaryParams, cellUniqueRefWf, refmutWf, ty_outlives_E]

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
