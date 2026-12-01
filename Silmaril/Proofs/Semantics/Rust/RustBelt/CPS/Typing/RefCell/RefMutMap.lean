module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Map.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMap

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Cell Shared.UniqueRef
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

attribute [local simp] closed_value_at fixed_value refMapStore refMapAfter refMapInvoke
  refMapArg refMapRead refMapBody letCall letCallInvoke endLifetimeExpr newExpr deleteExpr
  Expr.letCont Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder
  Expr.subst Expr.substEach Binder.names Binder.name? List.filterMap

variable [ElemG GF (constOF RefCellGhost)]

theorem refmut_map_callback_external_sat (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α ν call κ : Lft) :
    ExternalCtxSat (GF := GF)
      (callExternal ((refmutMapParams input output env iw ow ew α).external call)
        [lft_intersect α ν, call] κ) []
      ((refmutMapCallbackParams input output env iw ow ew (lft_intersect α ν)).external κ) :=
  ref_map_callback_external_sat input output env iw ow ew α ν call κ

private theorem wp_refmut_map_after (E : ExternalCtx) (call α ν β : Lft) (output original : PackedType GF)
    (tid : NaInvPoolName) (guard old count : Location) (γ : GName) (k result : Value) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
      packedBox (packedUniqueRef (lft_intersect α ν) output) tid [result] -∗
      mapsto guard 1 (.lit (.loc old)) -∗ mapsto (guard.shift 1) 1 (.lit (.loc count)) -∗
      ▷ freeable guard 1 2 -∗ lft_incl G.atomicName α β -∗
      naBorrow β tid refcellInvN (refcellInvariant tid count γ β original) -∗
      lft_tok G.atomicName 1 ν -∗ writerFragment γ ν -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗ packedBox (refmutType α output) tid [.lit (.loc guard)] -∗
        WP (Expr.app k.toExpr [Expr.lit (.loc guard)]) {{ _v, True }}) -∗
      WP (refMapAfter k.toExpr (.lit (.loc guard)) result.toExpr) {{ _v, True }} := by
  let ref := packedUniqueRef (lft_intersect α ν) output
  let tail := Expr.letIn .anon (deleteExpr 1 result.toExpr)
    (refMapStore k.toExpr (.lit (.loc guard)) (.var "ptr"))
  let post : Value → IProp GF := fun _ => iprop(True)
  iintro #HLft #HE Hpool HL Hresult Hvalue Hcount Hfree #Hincl #Hinv Hν Hfrag Hnext
  isimp only [show packedBox (packedUniqueRef (lft_intersect α ν) output) = boxOwnership 1 ref.own from rfl] at Hresult
  iunfold refMapAfter
  iapply wp_load_single_box_then ref.own (owned_size ref) tid result "ptr" tail (by simp [tail]) post $$
    Hresult [Hpool HL Hvalue Hcount Hfree Hν Hfrag Hnext]
  iintro %v Hloan Hspent
  isimp only [show ref.own tid [v] = uniqOwnership (lft_intersect α ν) output.own tid [v] from rfl] at Hloan
  cases v
  case' lit literal => cases literal
  case lit.loc ptr =>
    let addr := Expr.lit (.loc ptr)
    let store := refMapStore k.toExpr (.lit (.loc guard)) addr
    have inst : tail.subst "ptr" (Value.lit (.loc ptr)).toExpr =
        .letIn .anon (deleteExpr 1 result.toExpr) store := by
      simp [tail, store, addr, show (Value.lit (.loc ptr)).toExpr = Expr.lit (.loc ptr) from rfl]
    isimp only [inst]
    iapply wp_delete_then E [(call, [])] tid 1 (uninitOwnership 1) (uninit_ownership_has_size 1)
      result store (by simp [store, addr]) post $$
      HLft HE Hpool HL Hspent [Hvalue Hcount Hfree Hν Hfrag Hnext Hloan]
    iintro Hpool HL
    let jump := Expr.app k.toExpr [Expr.lit (.loc guard)]
    isimp only [show store = .letIn .anon (.write .na1 (.lit (.loc guard)) addr) jump from rfl]
    iapply wp_spawn_let .anon _ jump (by simp [jump])
    ihave Hwrite := wp_write_na (GF := GF) ⊤ guard (.lit (.loc old))
      (show addr.toValue = some (.lit (.loc ptr)) from rfl) $$ [Hvalue]
    · iapply later_intro $$ Hvalue
    iapply wp_wand $$ Hwrite
    iintro %_ ⟨_, Hvalue⟩
    inext
    iunfold Expr.substBinder
    iapply Hnext $$ Hpool HL [Hvalue Hcount Hfree Hloan Hν Hfrag]
    isimp only [show packedBox (refmutType α output) = boxOwnership 2 (refmutOwnership α output) from rfl,
      boxOwnership]
    isplitr [Hfree]
    · inext
      iexists [.lit (.loc ptr), .lit (.loc count)]
      isimp only [mapstoVec, refmutOwnership]
      iframe Hvalue Hcount
      -- The returned borrow changes the field while the writer debt stays at its original invariant.
      iexists ν, γ, β, original
      iunfold uniqOwnership at Hloan
      iframe Hloan Hincl Hinv Hν Hfrag
    · iexact Hfree
  all_goals
    iunfold uniqOwnership at Hloan
    icases Hloan with ⟨⟩

private theorem refmut_map_layout (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName) (vs : List Value) :
    (refmutType α ty).own tid vs ⊢ ⌜∃ value count : Location, vs = [.lit (.loc value), .lit (.loc count)]⌝ := by
  change refmutOwnership α ty tid vs ⊢ _
  unfold refmutOwnership
  split
  · exact pure_intro ⟨_, _, rfl⟩
  · exact false_elim

private theorem wp_refmut_map_read (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α call : Lft)
    (tid : NaInvPoolName) (f k guard e : Value) :
    let E := (refmutMapParams input output env iw ow ew α).external call;
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
      functionOwnership (refmutMapCallbackParams input output env iw ow ew) tid [f] -∗
      packedBox (refmutType α input) tid [guard] -∗ packedBox env tid [e] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗ packedBox (refmutType α output) tid [guard] -∗
        WP (Expr.app k.toExpr [guard.toExpr]) {{ _v, True }}) -∗
      WP (refMapRead f.toExpr k.toExpr guard.toExpr e.toExpr) {{ _v, True }} := by
  let E := (refmutMapParams input output env iw ow ew α).external call
  let L : LocalCtx := [(call, [])]
  let post : Value → IProp GF := fun _ => iprop(True)
  iintro #HLft #HE Hpool HL Hfn Hguard Henv Hnext
  isimp only [show packedBox (refmutType α input) = boxOwnership 2 (refmutType α input).own from rfl] at Hguard
  cases guard
  case' lit literal => cases literal
  case lit.loc l =>
    let g : Value := .lit (.loc l)
    let tail := refMapArg f.toExpr k.toExpr g.toExpr e.toExpr (.var "x'")
    iunfold boxOwnership at Hguard
    icases Hguard with ⟨⟨%vs, Hcells, Hown⟩, Hfree⟩
    iapply fupd_wp
    icases persistent_entails_right (later_mono (refmut_map_layout α input tid vs)) $$ Hown with ⟨Hshape, Hown⟩
    imod Hshape with %layout
    obtain ⟨value, count, rfl⟩ := layout
    have cells : mapstoVec (GF := GF) l 1 [.lit (.loc value), .lit (.loc count)] =
        iprop(mapsto l 1 (.lit (.loc value)) ∗ mapsto (l.shift 1) 1 (.lit (.loc count)) ∗ True) := rfl
    isimp only [cells] at Hcells
    icases later_sep.mp $$ Hcells with ⟨Hvalue, Htail⟩
    icases later_sep.mp $$ Htail with ⟨Hcount, _⟩
    imodintro
    isimp only [show refMapRead f.toExpr k.toExpr (Value.lit (.loc l)).toExpr e.toExpr =
      Expr.letIn (.named "x'") (.read .na1 (.lit (.loc l))) tail from rfl]
    iapply wp_spawn_let (.named "x'") _ tail (by simp [tail])
    ihave Hread := wp_read_na ⊤ l 1 (.lit (.loc value)) $$ Hvalue
    iapply wp_wand $$ Hread
    iintro %v ⟨%eq, Hvalue⟩
    subst v
    inext
    let address : Value := .lit (.loc value)
    let alloc := Expr.letIn .anon (.write .na1 (.var "r") address.toExpr)
      (refMapInvoke f.toExpr k.toExpr g.toExpr e.toExpr (.var "r"))
    have inst : Expr.substBinder (.named "x'") (Value.lit (.loc value)).toExpr tail =
        .letIn (.named "r") (newExpr 1) alloc := by simp [tail, alloc, address]
    isimp only [inst]
    isimp only [show (refmutType α input).own = refmutOwnership α input from rfl, refmutOwnership] at Hown
    icases Hown with ⟨%ν, %γ, %β, %original, Hloan, #Hincl, #Hinv, Hν, Hfrag⟩
    iapply wp_new_then E L tid 1 alloc (by simp [alloc]) post $$
      HLft HE Hpool HL [Hfn Henv Hvalue Hcount Hfree Hloan Hν Hfrag Hnext]
    iintro %x Hpool HL Hbox
    let invoke := refMapInvoke f.toExpr k.toExpr g.toExpr e.toExpr x.toExpr
    have inst : alloc.subst "r" x.toExpr =
        .letIn .anon (.write .na1 x.toExpr address.toExpr) invoke := by simp [alloc, invoke]
    isimp only [inst]
    let δ := lft_intersect α ν
    let src := packedUniqueRef δ input
    have own : src.own tid [address] =
        bor G.atomicName G.intersectionName (lft_intersect α ν) (ownedCells value input.own tid) := rfl
    isimp only [← own] at Hloan
    iapply wp_store_single_box_then src.own tid address x invoke (by simp [invoke]) post $$
      Hbox Hloan [Hpool HL Hfn Henv Hvalue Hcount Hfree Hν Hfrag Hnext]
    iintro Harg
    isimp only [← show packedBox (packedUniqueRef (lft_intersect α ν) input) = boxOwnership 1 src.own from rfl] at Harg
    isimp only [invoke]
    have mem : (call, α) ∈ E := by simp [E, refmutMapParams, refmutWf, ty_outlives_E]
    iapply wp_map_invoke E α ν call env (packedUniqueRef δ input) (packedUniqueRef δ output)
      (refmutMapCallbackParams input output env iw ow ew) rfl rfl mem
      (refmut_map_callback_external_sat input output env iw ow ew α ν call) tid f k g e x 1 $$
      HLft HE Hpool HL Hν Hfn Henv [Harg] [Hvalue Hcount Hfree Hfrag Hnext]
    · iexact Harg
    iintro %r Hpool HL Hν Hr
    isimp only [show g.toExpr = Expr.lit (.loc l) from rfl]
    iapply wp_refmut_map_after E call α ν β output original tid l value count γ k r $$
      HLft HE Hpool HL Hr Hvalue Hcount Hfree Hincl Hinv Hν Hfrag [Hnext]
    isimp only [show (Value.lit (.loc l)).toExpr = Expr.lit (.loc l) from rfl] at Hnext
    iexact Hnext
  all_goals
    iunfold boxOwnership at Hguard
    icases Hguard with ⟨⟩


private theorem wp_refmut_map_body (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α call : Lft)
    (tid : NaInvPoolName) (f k guard e : Value)
    (callback : TypedVal f (functionOwnership (refmutMapCallbackParams input output env iw ow ew))) :
    let E := (refmutMapParams input output env iw ow ew α).external call;
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
      packedBox (refmutType α input) tid [guard] -∗ packedBox env tid [e] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗ packedBox (refmutType α output) tid [guard] -∗
        WP (Expr.app k.toExpr [guard.toExpr]) {{ _v, True }}) -∗
      WP (refMapBody f.toExpr k.toExpr guard.toExpr e.toExpr) {{ _v, True }} := by
  let E := (refmutMapParams input output env iw ow ew α).external call
  iintro #HLft #HE Hpool HL Hguard Henv Hnext
  iapply wp_map_bind E call (refmutMapCallbackParams input output env iw ow ew) tid f k guard e callback $$
    HLft HE Hpool HL [Hguard Henv Hnext]
  iintro Hpool HL Hfn
  iapply wp_refmut_map_read input output env iw ow ew α call tid f k guard e $$
    HLft HE Hpool HL Hfn Hguard Henv Hnext

theorem wp_refmut_map_call (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α call : Lft)
    (tid : NaInvPoolName) (f k guard e : Value)
    (callback : TypedVal f (functionOwnership (refmutMapCallbackParams input output env iw ow ew))) :
    let E := (refmutMapParams input output env iw ow ew α).external call;
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
      packedBox (refmutType α input) tid [guard] -∗ packedBox env tid [e] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗ packedBox (refmutType α output) tid [guard] -∗
        WP (Expr.app k.toExpr [guard.toExpr]) {{ _v, True }}) -∗
      WP (Expr.app (refmutMap f).toExpr [k.toExpr, guard.toExpr, e.toExpr]) {{ _v, True }} := by
  let post : Value → IProp GF := fun _ => iprop(True)
  have beta : (▷ WP (refMapBody f.toExpr k.toExpr guard.toExpr e.toExpr) {{ post }}) ⊢
      WP (Expr.app (refmutMap f).toExpr [k.toExpr, guard.toExpr, e.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "return", .named "ref", .named "f"] _ (refmutMap f).closed [k, guard, e]
      (map_subst f k guard e) post
  iintro HLft HE Hpool HL Hguard Henv Hnext
  iapply beta
  inext
  iapply wp_refmut_map_body input output env iw ow ew α call tid f k guard e callback $$
    HLft HE Hpool HL Hguard Henv Hnext

theorem refmut_map_type (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (f : Value)
    (callback : TypedVal f (functionOwnership (refmutMapCallbackParams input output env iw ow ew))) :
    TypedVal (refmutMap f) (functionOwnership (refmutMapParams input output env iw ow ew)) := by
  apply typed_binary_value (refmutMapParams input output env iw ow ew) (.named "ref") (.named "f")
    _ (refmutMap f).closed (fun k g e => refMapBody f.toExpr k.toExpr g.toExpr e.toExpr) (map_subst f)
  intro α call tid k g e
  iintro #HLft #HE Hpool HL Hg He Hnext
  isimp only [show (refmutMapParams input output env iw ow ew α).args[0] = refmutType α input from rfl] at Hg
  isimp only [show (refmutMapParams input output env iw ow ew α).args[1] = env from rfl] at He
  isimp only [show (refmutMapParams input output env iw ow ew α).result = refmutType α output from rfl] at Hnext
  iapply wp_refmut_map_body input output env iw ow ew α call tid f k g e callback $$
    HLft HE Hpool HL Hg He [Hnext]
  iintro Hpool HL Hg
  iapply Hnext $$ %g Hpool HL Hg

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
