module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Map.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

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

attribute [local simp] closed_value_at fixed_value refMapStore refMapAfter refMapInvoke
  refMapArg refMapRead refMapBody letCall letCallInvoke endLifetimeExpr newExpr deleteExpr
  Expr.letCont Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder
  Expr.subst Expr.substEach Binder.names Binder.name? List.filterMap

private theorem external_entry (E : ExternalCtx) (edge : Lft × Lft) (mem : edge ∈ E) :
    externalCtx (GF := GF) E ⊢ lifetimeIncl edge.1 edge.2 := by
  induction E with
  | nil => exact (List.not_mem_nil mem).elim
  | cons entry rest ih =>
    change iprop(lifetimeIncl entry.1 entry.2 ∗ externalCtx rest) ⊢ _
    iintro ⟨Hentry, Hrest⟩
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      iexact Hentry
    · iapply ih tail $$ Hrest

private theorem external_entries (E F : ExternalCtx)
    (entails : ∀ edge ∈ F, externalCtx (GF := GF) E ⊢ lifetimeIncl edge.1 edge.2) :
    externalCtx (GF := GF) E ⊢ externalCtx F := by
  induction F with
  | nil =>
    iintro _
    iunfold externalCtx
    itrivial
  | cons edge rest ih =>
    change externalCtx E ⊢ iprop(lifetimeIncl edge.1 edge.2 ∗ externalCtx rest)
    iintro #HE
    isplit
    · iapply entails edge List.mem_cons_self $$ HE
    · iapply ih (fun e h => entails e (List.mem_cons_of_mem _ h)) $$ HE

private theorem external_outlives {ty : PackedType GF} (wf : TyWf ty)
    (E : ExternalCtx) (α β : Lft) (edge : Lft × Lft)
    (shorten : externalCtx (GF := GF) E ⊢ lifetimeIncl α β)
    (original : ∀ e ∈ ty_outlives_E wf β, e ∈ E) (mem : edge ∈ ty_outlives_E wf α) :
    externalCtx (GF := GF) E ⊢ lifetimeIncl edge.1 edge.2 := by
  obtain ⟨κ, hκ, rfl⟩ := List.mem_map.mp mem
  have outer : (β, κ) ∈ ty_outlives_E wf β := List.mem_map.mpr ⟨κ, hκ, rfl⟩
  iintro #HE
  ihave #Hαβ := shorten $$ HE
  ihave #Hβ := external_entry E (β, κ) (original _ outer) $$ HE
  isimp only [show lifetimeIncl (GF := GF) α β = lft_incl G.atomicName α β from rfl] at Hαβ
  isimp only [show lifetimeIncl (GF := GF) β κ = lft_incl G.atomicName β κ from rfl] at Hβ
  isimp only [show lifetimeIncl (GF := GF) (α, κ).1 (α, κ).2 = lft_incl G.atomicName α κ from rfl]
  iapply lft_incl_trans G.atomicName α β κ $$ Hαβ Hβ

variable [ElemG GF (constOF RefCellGhost)]

theorem ref_map_callback_external_sat (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α ν call κ : Lft) :
    ExternalCtxSat (GF := GF)
      (callExternal ((refMapParams input output env iw ow ew α).external call)
        [lft_intersect α ν, call] κ) []
      ((refMapCallbackParams input output env iw ow ew (lft_intersect α ν)).external κ) := by
  let δ := lft_intersect α ν
  let E := (refMapParams input output env iw ow ew α).external call
  let F := callExternal E [δ, call] κ
  let target := (refMapCallbackParams input output env iw ow ew δ).external κ
  have memOuter (edge : Lft × Lft) (mem : edge ∈ E) : edge ∈ F := by
    simp [F, callExternal, mem]
  have mid : (κ, δ) ∈ F := by simp [F, callExternal]
  have caller : (κ, call) ∈ F := by simp [F, callExternal]
  have short : externalCtx (GF := GF) F ⊢ lifetimeIncl δ α := by
    change externalCtx (GF := GF) F ⊢ lft_incl G.atomicName δ α
    iintro _
    iapply lft_intersect_incl_l
  have iOut (e : Lft × Lft) (h : e ∈ ty_outlives_E iw α) : e ∈ F :=
    memOuter e (by simp [E, refMapParams, refWf, h])
  have oOut (e : Lft × Lft) (h : e ∈ ty_outlives_E ow α) : e ∈ F :=
    memOuter e (by simp [E, refMapParams, refWf, h])
  have eOut (e : Lft × Lft) (h : e ∈ ty_outlives_E ew call) : e ∈ F :=
    memOuter e (by simp [E, refMapParams, refWf, h])
  have obligations (edge : Lft × Lft) (h : edge ∈ target) :
      externalCtx (GF := GF) F ⊢ lifetimeIncl edge.1 edge.2 := by
    change edge ∈ ew.wfE ++ (iw.wfE ++ ty_outlives_E iw δ) ++ ty_outlives_E ew κ ++
      [(κ, δ)] ++ (ow.wfE ++ ty_outlives_E ow δ) ++ [(κ, δ)] at h
    simp only [List.mem_append, List.mem_singleton, or_assoc] at h
    rcases h with h | h | h | h | h | h | h | h
    · exact external_entry F edge (memOuter edge (by simp [E, refMapParams, refWf, h]))
    · exact external_entry F edge (memOuter edge (by simp [E, refMapParams, refWf, h]))
    · exact external_outlives iw F δ α edge short iOut h
    · exact external_outlives ew F κ call edge (external_entry F (κ, call) caller) eOut h
    · subst edge
      exact external_entry F (κ, δ) mid
    · exact external_entry F edge (memOuter edge (by simp [E, refMapParams, refWf, h]))
    · exact external_outlives ow F δ α edge short oOut h
    · subst edge
      exact external_entry F (κ, δ) mid
  intro q
  iintro _ !> HE
  iapply external_entries F target obligations $$ HE


omit [ElemG GF (constOF RefCellGhost)] in
/-- Invoke the lexical map callback with its boxed arguments and recover the
original lifetime loans when the callback returns. -/
theorem wp_map_invoke (E : ExternalCtx) (α ν call : Lft) (env input output : PackedType GF)
    (fp : Lft → FunctionParams GF 2)
    (inputs : (fp (lft_intersect α ν)).args = #v[env, input])
    (result : (fp (lft_intersect α ν)).result = output)
    (mem : (call, α) ∈ E)
    (external : ∀ κ, ExternalCtxSat (GF := GF) (callExternal E [lft_intersect α ν, call] κ) [] ((fp (lft_intersect α ν)).external κ))
    (tid : NaInvPoolName) (f k guard e arg : Value) (p : Qp) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
      lft_tok G.atomicName p ν -∗ functionOwnership fp tid [f] -∗
      packedBox env tid [e] -∗ packedBox input tid [arg] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗ lft_tok G.atomicName p ν -∗
        packedBox output tid [r] -∗ WP (refMapAfter k.toExpr guard.toExpr r.toExpr) {{ _v, True }}) -∗
      WP (refMapInvoke f.toExpr k.toExpr guard.toExpr e.toExpr arg.toExpr) {{ _v, True }} := by
  let L : LocalCtx := [(call, [])]
  let δ := lft_intersect α ν
  let args := #v[e, arg]
  let post : Value → IProp GF := fun _ => iprop(True)
  let body := refMapAfter k.toExpr guard.toExpr (.var "result")
  have bodyClosed : body.Closed (Binder.names [.named "_k", .named "result"]) := by simp [body]
  let ret := Value.recursive (.named "_k") [.named "result"] body bodyClosed
  let invoke := letCallInvoke f.toExpr [e.toExpr, arg.toExpr]
  have invokeClosed : invoke.Closed ["_k"] := by simp [invoke]
  have aliveA : LocalLifetimeAlive (GF := GF) E L α := cell_alive_of_external E α call mem
  have aliveCall : LocalLifetimeAlive (GF := GF) E L call :=
    lctx_lft_alive_local E L call [] (by simp [L]) (by simp)
  iintro #HLft #HE Hpool HL Hν Hfn Henv Harg Hnext
  isimp only [show refMapInvoke f.toExpr k.toExpr guard.toExpr e.toExpr arg.toExpr =
    Expr.letIn (.named "_k") ret.toExpr invoke from rfl]
  iapply wp_spawn_let (.named "_k") _ invoke invokeClosed
  iapply wp_value (show Language.IntoVal ret.toExpr ret from ⟨rfl⟩)
  inext
  have inst : Expr.substBinder (.named "_k") ret.toExpr invoke = callValues f args ret := by
    simp [invoke, callValues, endCallCont, endCallBody, args]
    rfl
  isimp only [inst]
  iapply fupd_wp
  isimp only [← local_ctx_at_one [(call, [])]] at HL
  icases (local_ctx_half 1 L).mp $$ HL with ⟨HL, HR⟩
  imod aliveA ⊤ (1 : Qp).half CoPset.subseteq_top $$ HE HL with ⟨%a, Hα, HrestoreA⟩
  imod aliveCall ⊤ (1 : Qp).half CoPset.subseteq_top $$ HE HR with ⟨%b, Hcall, HrestoreCall⟩
  icases lft_intersect_acc G.atomicName α ν a p $$ Hα Hν with ⟨%d, Hδ, HreturnA⟩
  ihave Hδ : lft_tok G.atomicName d δ $$ [Hδ]
  · iexact Hδ
  icases lft_intersect_acc G.atomicName δ call d b $$ Hδ Hcall with ⟨%q, Hloan, HreturnCall⟩
  have parents : [δ, call].foldr lft_intersect static = lft_intersect δ call := by
    simp only [List.foldr_cons, List.foldr_nil, lft_intersect, static, disjUnion_empty_right]
  imodintro
  iapply type_call_iris_borrowed_values E [] [δ, call] δ fp args q 1 tid f ret
    external $$
    HLft HE Hpool [] [Hloan] Hfn [Henv Harg] [HrestoreA HrestoreCall HreturnA HreturnCall Hnext]
  · iunfold localCtxAt
    itrivial
  · isimp only [parents]
    iexact Hloan
  · have inputs : functionInputs (fp δ) args =
        [.hasty e.toExpr (packedBox env)] ++ [.hasty arg.toExpr (packedBox input)] := by
      unfold functionInputs
      rw [show (fp δ).args = #v[env, input] from inputs]
      rfl
    isimp only [inputs]
    iapply (type_ctx_append tid _ _).mpr
    isplitl [Henv]
    · iapply (type_ctx_value tid e (packedBox env)).mpr $$ Henv
    · iapply (type_ctx_value tid arg (packedBox input)).mpr $$ Harg
  iunfold borrowedCallResult
  iintro %r Hpool _ Hloan Hr
  isimp only [parents] at Hloan
  icases HreturnCall $$ Hloan with ⟨Hδ, Hcall⟩
  icases HreturnA $$ Hδ with ⟨Hα, Hν⟩
  iapply fupd_wp
  imod HrestoreA $$ Hα with HL
  imod HrestoreCall $$ Hcall with HR
  ihave HL := (local_ctx_half 1 L).mpr $$ [$HL $HR]
  isimp only [local_ctx_at_one L] at HL
  imodintro
  have retInst : body.substValues [.named "_k", .named "result"] [ret, r] =
      some (refMapAfter k.toExpr guard.toExpr r.toExpr) := by
    simp [body, Expr.substValues, Expr.substList]
  have beta : (▷ WP (refMapAfter k.toExpr guard.toExpr r.toExpr) {{ post }}) ⊢
      WP (Expr.app ret.toExpr [r.toExpr]) {{ post }} :=
    wp_rec_values (.named "_k") [.named "result"] body bodyClosed [r] retInst post
  iapply beta
  inext
  iapply Hnext $$ %r Hpool HL Hν [Hr]
  isimp only [show (fp δ).result = output from result] at Hr
  iexact Hr


theorem wp_ref_map_invoke (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α ν call : Lft)
    (tid : NaInvPoolName) (f k guard e arg : Value) (p : Qp) :
    let E := (refMapParams input output env iw ow ew α).external call;
    let δ := lft_intersect α ν;
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
      lft_tok G.atomicName p ν -∗ functionOwnership (refMapCallbackParams input output env iw ow ew) tid [f] -∗
      packedBox env tid [e] -∗ packedBox (sharedRef δ input) tid [arg] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗ lft_tok G.atomicName p ν -∗
        packedBox (sharedRef δ output) tid [r] -∗ WP (refMapAfter k.toExpr guard.toExpr r.toExpr) {{ _v, True }}) -∗
      WP (refMapInvoke f.toExpr k.toExpr guard.toExpr e.toExpr arg.toExpr) {{ _v, True }} :=
  wp_map_invoke ((refMapParams input output env iw ow ew α).external call) α ν call env
    (sharedRef (lft_intersect α ν) input) (sharedRef (lft_intersect α ν) output)
    (refMapCallbackParams input output env iw ow ew) rfl rfl
    (by simp [refMapParams, refWf, ty_outlives_E])
    (ref_map_callback_external_sat input output env iw ow ew α ν call) tid f k guard e arg p

private theorem wp_ref_map_after (E : ExternalCtx) (call α ν β : Lft) (output original : PackedType GF)
    (tid : NaInvPoolName) (guard old count : Location) (γ : GName) (p : Qp) (k result : Value) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
      packedBox (sharedRef (lft_intersect α ν) output) tid [result] -∗
      mapsto guard 1 (.lit (.loc old)) -∗ mapsto (guard.shift 1) 1 (.lit (.loc count)) -∗
      ▷ freeable guard 1 2 -∗ lft_incl G.atomicName α β -∗
      naBorrow β tid refcellInvN (refcellInvariant tid count γ β original) -∗
      lft_tok G.atomicName p ν -∗ readerFragment γ ν p oneReader -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗ packedBox (refType α output) tid [.lit (.loc guard)] -∗
        WP (Expr.app k.toExpr [Expr.lit (.loc guard)]) {{ _v, True }}) -∗
      WP (refMapAfter k.toExpr (.lit (.loc guard)) result.toExpr) {{ _v, True }} := by
  let ref := sharedRef (lft_intersect α ν) output
  let tail := Expr.letIn .anon (deleteExpr 1 result.toExpr)
    (refMapStore k.toExpr (.lit (.loc guard)) (.var "ptr"))
  let post : Value → IProp GF := fun _ => iprop(True)
  iintro #HLft #HE Hpool HL Hresult Hvalue Hcount Hfree #Hincl #Hinv Hν Hfrag Hnext
  isimp only [show packedBox (sharedRef (lft_intersect α ν) output) = boxOwnership 1 ref.own from rfl] at Hresult
  iunfold refMapAfter
  iapply wp_load_single_box_then ref.own (owned_size ref) tid result "ptr" tail (by simp [tail]) post $$
    Hresult [Hpool HL Hvalue Hcount Hfree Hν Hfrag Hnext]
  iintro %v Hshr Hspent
  isimp only [show ref.own tid [v] = shrOwnership (output.shared (lft_intersect α ν)) tid [v] from rfl] at Hshr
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
      HLft HE Hpool HL Hspent [Hvalue Hcount Hfree Hν Hfrag Hnext Hshr]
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
    iapply Hnext $$ Hpool HL [Hvalue Hcount Hfree Hshr Hν Hfrag]
    isimp only [show packedBox (refType α output) = boxOwnership 2 (refOwnership α output) from rfl,
      boxOwnership]
    isplitr [Hfree]
    · inext
      iexists [.lit (.loc ptr), .lit (.loc count)]
      isimp only [mapstoVec, refOwnership, refView]
      iframe Hvalue Hcount
      iexists ν, p, γ, β, original
      iunfold shrOwnership at Hshr
      iframe Hshr Hincl Hinv Hν Hfrag
    · iexact Hfree
  all_goals
    iunfold shrOwnership at Hshr
    icases Hshr with ⟨⟩

private theorem ref_map_layout (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName) (vs : List Value) :
    (refType α ty).own tid vs ⊢ ⌜∃ value count : Location, vs = [.lit (.loc value), .lit (.loc count)]⌝ := by
  change refOwnership α ty tid vs ⊢ _
  unfold refOwnership
  split
  · exact pure_intro ⟨_, _, rfl⟩
  · exact false_elim

private theorem wp_ref_map_read (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α call : Lft)
    (tid : NaInvPoolName) (f k guard e : Value) :
    let E := (refMapParams input output env iw ow ew α).external call;
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
      functionOwnership (refMapCallbackParams input output env iw ow ew) tid [f] -∗
      packedBox (refType α input) tid [guard] -∗ packedBox env tid [e] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗ packedBox (refType α output) tid [guard] -∗
        WP (Expr.app k.toExpr [guard.toExpr]) {{ _v, True }}) -∗
      WP (refMapRead f.toExpr k.toExpr guard.toExpr e.toExpr) {{ _v, True }} := by
  let E := (refMapParams input output env iw ow ew α).external call
  let L : LocalCtx := [(call, [])]
  let post : Value → IProp GF := fun _ => iprop(True)
  iintro #HLft #HE Hpool HL Hfn Hguard Henv Hnext
  isimp only [show packedBox (refType α input) = boxOwnership 2 (refType α input).own from rfl] at Hguard
  cases guard
  case' lit literal => cases literal
  case lit.loc l =>
    let g : Value := .lit (.loc l)
    let tail := refMapArg f.toExpr k.toExpr g.toExpr e.toExpr (.var "x'")
    iunfold boxOwnership at Hguard
    icases Hguard with ⟨⟨%vs, Hcells, Hown⟩, Hfree⟩
    iapply fupd_wp
    icases persistent_entails_right (later_mono (ref_map_layout α input tid vs)) $$ Hown with ⟨Hshape, Hown⟩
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
    isimp only [show (refType α input).own = refOwnership α input from rfl, refOwnership] at Hown
    icases Hown with ⟨%ν, %p, %γ, %β, %original, Hview, Hν, Hfrag⟩
    iunfold refView at Hview
    icases Hview with ⟨Hshr, #Hincl, #Hinv⟩
    iapply wp_new_then E L tid 1 alloc (by simp [alloc]) post $$
      HLft HE Hpool HL [Hfn Henv Hvalue Hcount Hfree Hshr Hν Hfrag Hnext]
    iintro %x Hpool HL Hbox
    let invoke := refMapInvoke f.toExpr k.toExpr g.toExpr e.toExpr x.toExpr
    have inst : alloc.subst "r" x.toExpr =
        .letIn .anon (.write .na1 x.toExpr address.toExpr) invoke := by simp [alloc, invoke]
    isimp only [inst]
    let δ := lft_intersect α ν
    let src := sharedRef δ input
    have own : src.own tid [address] = input.shared (lft_intersect α ν) tid value := rfl
    isimp only [← own] at Hshr
    iapply wp_store_single_box_then src.own tid address x invoke (by simp [invoke]) post $$
      Hbox Hshr [Hpool HL Hfn Henv Hvalue Hcount Hfree Hν Hfrag Hnext]
    iintro Harg
    isimp only [← show packedBox (sharedRef (lft_intersect α ν) input) = boxOwnership 1 src.own from rfl] at Harg
    isimp only [invoke]
    iapply wp_ref_map_invoke input output env iw ow ew α ν call tid f k g e x p $$
      HLft HE Hpool HL Hν Hfn Henv Harg [Hvalue Hcount Hfree Hfrag Hnext]
    iintro %r Hpool HL Hν Hr
    isimp only [show g.toExpr = Expr.lit (.loc l) from rfl]
    iapply wp_ref_map_after E call α ν β output original tid l value count γ p k r $$
      HLft HE Hpool HL Hr Hvalue Hcount Hfree Hincl Hinv Hν Hfrag [Hnext]
    isimp only [show (Value.lit (.loc l)).toExpr = Expr.lit (.loc l) from rfl] at Hnext
    iexact Hnext
  all_goals
    iunfold boxOwnership at Hguard
    icases Hguard with ⟨⟩


omit [ElemG GF (constOF RefCellGhost)] in
theorem wp_map_bind (E : ExternalCtx) (call : Lft) (fp : Lft → FunctionParams GF 2)
    (tid : NaInvPoolName) (f k guard e : Value) (callback : TypedVal f (functionOwnership fp)) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗ functionOwnership fp tid [f] -∗
        WP (refMapRead f.toExpr k.toExpr guard.toExpr e.toExpr) {{ _v, True }}) -∗
      WP (refMapBody f.toExpr k.toExpr guard.toExpr e.toExpr) {{ _v, True }} := by
  let L : LocalCtx := [(call, [])]
  let tail := refMapRead (.var "call_once") k.toExpr guard.toExpr e.toExpr
  iintro #HLft #HE Hpool HL Hnext
  iunfold refMapBody
  iapply wp_spawn_let (.named "call_once") _ tail (by simp [tail])
  ihave Htyped := callback E L
  iunfold typedInstruction at Htyped
  ihave Hvalue := Htyped $$ %tid HLft HE Hpool HL []
  · iunfold typeCtx
    itrivial
  iapply fupd_wp
  imod (wp_value_fupd (show Language.IntoVal f.toExpr f from ⟨rfl⟩)).mp $$
    Hvalue with ⟨Hpool, HL, Hfn⟩
  imodintro
  iapply wp_value (show Language.IntoVal f.toExpr f from ⟨rfl⟩)
  inext
  ihave Hfn := (type_ctx_value tid f (functionOwnership fp)).mp $$ Hfn
  have inst : Expr.substBinder (.named "call_once") f.toExpr tail =
      refMapRead f.toExpr k.toExpr guard.toExpr e.toExpr := by simp [tail]
  isimp only [inst]
  iapply Hnext $$ Hpool HL Hfn

private theorem wp_ref_map_body (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α call : Lft)
    (tid : NaInvPoolName) (f k guard e : Value)
    (callback : TypedVal f (functionOwnership (refMapCallbackParams input output env iw ow ew))) :
    let E := (refMapParams input output env iw ow ew α).external call;
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
      packedBox (refType α input) tid [guard] -∗ packedBox env tid [e] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗ packedBox (refType α output) tid [guard] -∗
        WP (Expr.app k.toExpr [guard.toExpr]) {{ _v, True }}) -∗
      WP (refMapBody f.toExpr k.toExpr guard.toExpr e.toExpr) {{ _v, True }} := by
  let E := (refMapParams input output env iw ow ew α).external call
  iintro #HLft #HE Hpool HL Hguard Henv Hnext
  iapply wp_map_bind E call (refMapCallbackParams input output env iw ow ew) tid f k guard e callback $$
    HLft HE Hpool HL [Hguard Henv Hnext]
  iintro Hpool HL Hfn
  iapply wp_ref_map_read input output env iw ow ew α call tid f k guard e $$
    HLft HE Hpool HL Hfn Hguard Henv Hnext

omit [ElemG GF (constOF RefCellGhost)] in
theorem map_subst (f k g e : Value) :
    (refMapBody f.toExpr (.var "return") (.var "ref") (.var "f")).substValues
      [.anon, .named "return", .named "ref", .named "f"] [refMap f, k, g, e] =
        some (refMapBody f.toExpr k.toExpr g.toExpr e.toExpr) := by
  simp [Expr.substValues, Expr.substList]

theorem wp_ref_map_call (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α call : Lft)
    (tid : NaInvPoolName) (f k guard e : Value)
    (callback : TypedVal f (functionOwnership (refMapCallbackParams input output env iw ow ew))) :
    let E := (refMapParams input output env iw ow ew α).external call;
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
      packedBox (refType α input) tid [guard] -∗ packedBox env tid [e] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗ packedBox (refType α output) tid [guard] -∗
        WP (Expr.app k.toExpr [guard.toExpr]) {{ _v, True }}) -∗
      WP (Expr.app (refMap f).toExpr [k.toExpr, guard.toExpr, e.toExpr]) {{ _v, True }} := by
  let post : Value → IProp GF := fun _ => iprop(True)
  have beta : (▷ WP (refMapBody f.toExpr k.toExpr guard.toExpr e.toExpr) {{ post }}) ⊢
      WP (Expr.app (refMap f).toExpr [k.toExpr, guard.toExpr, e.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "return", .named "ref", .named "f"] _ (refMap f).closed [k, guard, e]
      (map_subst f k guard e) post
  iintro HLft HE Hpool HL Hguard Henv Hnext
  iapply beta
  inext
  iapply wp_ref_map_body input output env iw ow ew α call tid f k guard e callback $$
    HLft HE Hpool HL Hguard Henv Hnext

omit [ElemG GF (constOF RefCellGhost)] in
theorem typed_binary_value {A : Type} (fp : A → FunctionParams GF 2)
    (left right : Binder) (body : Expr)
    (closed : body.Closed (Binder.names [.anon, .named "return", left, right]))
    (inst : Value → Value → Value → Expr)
    (subst : ∀ k a b : Value, body.substValues [.anon, .named "return", left, right]
      [.recursive .anon [.named "return", left, right] body closed, k, a, b] = some (inst k a b))
    (run : ∀ w call tid k a b,
      ⊢ lftCtx -∗ externalCtx ((fp w).external call) -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
        packedBox (fp w).args[0] tid [a] -∗ packedBox (fp w).args[1] tid [b] -∗
        (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
          packedBox (fp w).result tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ _v, True }}) -∗
        WP (inst k a b) {{ _v, True }}) :
    TypedVal (.recursive .anon [.named "return", left, right] body closed) (functionOwnership fp) := by
  let params : Vector Binder 2 := #v[left, right]
  let fn := Value.recursive .anon [.named "return", left, right] body closed
  have checked (w : A) (call : Lft) (k : Value) (args : Vector Value 2) :
      ⊢ typedBody ((fp w).external call) [(call, [])] [returnCont call k (packedBox (fp w).result)]
        (functionInputs (fp w) args) (functionBody .anon (.named "return") params body closed k args) := by
    let a := args[0]
    let b := args[1]
    have pair : args = #v[a, b] := by
      apply Vector.ext
      intro i hi
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> rfl
    have values : args.toList = [a, b] := congrArg Vector.toList pair
    have sigPair : (fp w).args = #v[(fp w).args[0], (fp w).args[1]] := by
      apply Vector.ext
      intro i hi
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> rfl
    let aEntry := TypeCtxEntry.hasty a.toExpr (packedBox (fp w).args[0])
    let bEntry := TypeCtxEntry.hasty b.toExpr (packedBox (fp w).args[1])
    have inputs : functionInputs (fp w) args = [aEntry, bEntry] := by
      unfold functionInputs
      rw [values, show (fp w).args.toList = _ from congrArg Vector.toList sigPair]
      rfl
    have reduced : functionBody .anon (.named "return") params body closed k args = inst k a b := by
      unfold functionBody
      rw [values]
      exact congrArg (fun e : Option Expr => e.getD body) (subst k a b)
    let E := (fp w).external call
    let ret : ContCtxEntry GF := returnCont call k (packedBox (fp w).result)
    rw [inputs, reduced]
    change ⊢ typedBody E [(call, [])] [ret] [aEntry, bEntry] (inst k a b)
    iunfold typedBody
    iintro %tid #HLft #HE Hpool HL HC Hargs
    have split : typeCtx tid [aEntry, bEntry] ⊢ typeCtx tid [aEntry] ∗ typeCtx tid [bEntry] :=
      (type_ctx_append tid [aEntry] [bEntry]).mp
    icases split $$ Hargs with ⟨Ha, Hb⟩
    ihave Ha := (type_ctx_value tid a (packedBox (fp w).args[0])).mp $$ Ha
    ihave Hb := (type_ctx_value tid b (packedBox (fp w).args[1])).mp $$ Hb
    iapply run w call tid k a b $$ HLft HE Hpool HL Ha Hb [HC]
    iintro %r Hpool HL Hbox
    have jump : ⊢ typedBody E [(call, [])] [ret] [.hasty r.toExpr (packedBox (fp w).result)]
        (.app k.toExpr [r.toExpr]) := typed_body_jump E [ret] ret (Vector.singleton r) List.mem_cons_self
    ihave Hjump := jump
    iunfold typedBody at Hjump
    iapply Hjump $$ %tid HLft HE Hpool HL HC [Hbox]
    iapply (type_ctx_value tid r (packedBox (fp w).result)).mpr $$ Hbox
  intro E L
  iunfold typedInstruction
  iintro %tid _ _ Hpool HL _
  iapply wp_value (show Language.IntoVal fn.toExpr fn from ⟨rfl⟩)
  iframe Hpool HL
  isimp only [show Value.recursive .anon [.named "return", left, right] body closed = fn from rfl]
  iapply (type_ctx_value tid fn (functionOwnership fp)).mpr
  have typed := function_value_own fp .anon (.named "return") params body closed checked tid
  change ⊢ functionOwnership fp tid [fn] at typed
  iapply typed

theorem ref_map_type (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (f : Value)
    (callback : TypedVal f (functionOwnership (refMapCallbackParams input output env iw ow ew))) :
    TypedVal (refMap f) (functionOwnership (refMapParams input output env iw ow ew)) := by
  apply typed_binary_value (refMapParams input output env iw ow ew) (.named "ref") (.named "f")
    _ (refMap f).closed (fun k g e => refMapBody f.toExpr k.toExpr g.toExpr e.toExpr) (map_subst f)
  intro α call tid k g e
  iintro #HLft #HE Hpool HL Hg He Hnext
  isimp only [show (refMapParams input output env iw ow ew α).args[0] = refType α input from rfl] at Hg
  isimp only [show (refMapParams input output env iw ow ew α).args[1] = env from rfl] at He
  isimp only [show (refMapParams input output env iw ow ew α).result = refType α output from rfl] at Hnext
  iapply wp_ref_map_body input output env iw ow ew α call tid f k g e callback $$
    HLft HE Hpool HL Hg He [Hnext]
  iintro Hpool HL Hg
  iapply Hnext $$ %g Hpool HL Hg

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
