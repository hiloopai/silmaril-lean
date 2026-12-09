module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Function.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Recursive.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Copy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Traits.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI Iris.ProgramLogic Lifetime Packed

variable {Γ : List VarSort} {m n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)
set_option backward.isDefEq.respectTransparency false

private theorem capture_from_traits {ty : Ty Γ} (copy : HasTrait [] .copy ty)
    (send : HasTrait [] .send ty) (env : Env GF Γ) :
    PackedCopy (ty.interp env).ty ∧ Send (ty.interp env).ty :=
  ⟨copy.sound_unconditional env, send.sound_unconditional env⟩

mutual
  theorem capture_ty_sound {Γ : List VarSort} {ty : Ty Γ} (witness : CaptureTy Γ ty) (env : Env GF Γ) :
      PackedCopy (ty.interp env).ty ∧ Send (ty.interp env).ty :=
    match witness with
    | .traits copy send => capture_from_traits copy send env
    | .boolean => capture_from_traits .boolean .boolean env
    | .integer => capture_from_traits .integer .integer env
    | .uninit width => capture_from_traits (.uninit width) (.uninit width) env
    | .function sig => capture_from_traits
        (.function sig.args sig.result sig.declared) (.function sig.args sig.result sig.declared) env
    | .shared sync => capture_from_traits (.sharedCopy _ _) (.sharedSend sync) env
    | .product witnesses => by
      have traits := capture_fields_sound witnesses env
      exact ⟨product_copy _ (fun _ mem => (traits _ mem).1), product_send _ (fun _ mem => (traits _ mem).2)⟩
    | .sum witnesses => by
      have traits := capture_fields_sound witnesses env
      exact ⟨sum_copy _ (fun _ mem => (traits _ mem).1), sum_send _ (fun _ mem => (traits _ mem).2)⟩
  termination_by structural witness

  theorem capture_fields_sound {Γ : List VarSort} {n : Nat} {tys : Types Γ n}
      (witness : CaptureTypes Γ tys) (env : Env GF Γ) :
      ∀ t ∈ (tys.interp env).toList.map (·.ty), PackedCopy t ∧ Send t :=
    match witness with
    | .nil => fun _ member => nomatch member
    | .cons (ty := ty) (rest := rest) head tail => by
      rw [Types.interp, Vector.toList_cast, Vector.toList_append]
      change ∀ t ∈ (ty.interp env).ty :: (rest.interp env).toList.map (·.ty), _
      intro t member
      rcases List.mem_cons.mp member with rfl | mem
      · exact capture_ty_sound head env
      · exact capture_fields_sound tail env t mem
  termination_by structural witness
end

theorem capture_context_copy {T : Resources Γ} (checked : CaptureContext Γ T)
    (env : Env GF Γ) (tid : NaInvPoolName) : Persistent (typeCtx tid (T.interp env)) := by
  induction checked with
  | nil => exact inferInstanceAs (Persistent (iprop(True) : IProp GF))
  | @cons path ty tail head _ ih =>
    letI (vs : List Value) : Persistent ((ty.interp env).ty.own tid vs) :=
      (capture_ty_sound head env).1.own_copy tid vs
    letI : Persistent (typeCtx tid (tail.interp env)) := ih
    change Persistent (iprop((∃ v : Value, ⌜evalPath (path.interp env) = some v⌝ ∗
      (ty.interp env).ty.own tid [v]) ∗ typeCtx tid (tail.interp env)) : IProp GF)
    infer_instance

theorem capture_context_send {T : Resources Γ} (checked : CaptureContext Γ T)
    (env : Env GF Γ) (source receiver : NaInvPoolName) :
    typeCtx source (T.interp env) ⊢ typeCtx receiver (T.interp env) := by
  induction checked with
  | nil => exact .rfl
  | @cons path ty tail head _ ih =>
    change iprop(typeCtxEntry source (.hasty (path.interp env) (ty.interp env).ty.own) ∗
      typeCtx source (tail.interp env)) ⊢
      iprop(typeCtxEntry receiver (.hasty (path.interp env) (ty.interp env).ty.own) ∗
        typeCtx receiver (tail.interp env))
    iintro ⟨Hentry, Htail⟩
    isplitl [Hentry]
    · iunfold typeCtxEntry at Hentry
      iunfold typeCtxEntry
      icases Hentry with ⟨%v, %evaluation, Hown⟩
      iexists v
      isplit
      · ipureintro
        exact evaluation
      · iapply (capture_ty_sound head env).2 source receiver [v] $$ Hown
    · iapply ih $$ Htail

private theorem close_recursive (env : Env GF Γ) (captures : List (String × Val Γ))
    (self : Binder) (params : List Binder) (body : Expr)
    (fresh : ∀ x ∈ captures.map Prod.fst, x ∉ Binder.names (self :: params)) :
    closeCaptures env captures (.recursive self params body) =
      .recursive self params (closeCaptures env captures body) := by
  induction captures with
  | nil => rfl
  | cons capture rest ih =>
    rcases capture with ⟨name, value⟩
    have head := fresh name List.mem_cons_self
    have tail := fun x mem => fresh x (List.mem_cons_of_mem name mem)
    simp only [closeCaptures, List.foldr_cons] at ih ⊢
    rw [ih tail, Expr.subst, ite_eq_right head]

theorem function_code_eq (fn : FunctionIntro Γ n) (env : Env GF Γ) :
    fn.code.interp env = (fn.value env).toExpr :=
  close_recursive env fn.captures fn.self (.named fn.ret :: fn.params.toList) fn.body fn.fresh

theorem function_intro_own (fn : FunctionIntro Γ n) (sig : CallSignature Γ m n)
    {E : Edges Γ} {T : Resources Γ} (captures : CaptureContext Γ T)
    (body : fn.BodyValid sig E T GF) (env : Env GF Γ) (tid : NaInvPoolName) :
    ⊢ externalCtx (E.interp env) -∗ typeCtx tid (T.interp env) -∗
      functionOwnership (sig.interp env) tid [fn.value env] :=
  function_closure_own (E.interp env) (sig.interp env) fn.self fn.ret fn.params (fn.closedBody env)
    (fn.closedBody_closed env) (T.interp env) (capture_context_copy captures env)
    (capture_context_send captures env)
    (fun x fresh ret args => body env x fresh (fn.value env) ret args) tid

theorem function_intro_valid (fn : FunctionIntro Γ n) (sig : CallSignature Γ m n)
    {E : Edges Γ} {L : LocalLifetimes Γ} {T : Resources Γ} (captures : CaptureContext Γ T)
    (body : fn.BodyValid sig E T GF) : (fn.instruction sig E L T).Valid GF := by
  intro env
  have expression := function_code_eq fn env
  have output (r : Value) : ((fn.instruction sig E L T).output).interp (env.extend (s := .val) r) =
      [.hasty r.toExpr (functionOwnership (sig.interp env))] := by
    change [TypeCtxEntry.hasty r.toExpr ((sig.type.rename (fun i => .there i)).interp (env.extend (s := .val) r)).ty.own] = _
    rw [Ty.interp_weaken]
    rfl
  change ⊢ typedInstruction (E.interp env) (L.interp env) (T.interp env) (fn.code.interp env)
    (fun r => ((fn.instruction sig E L T).output).interp (env.extend (s := .val) r))
  simp only [expression, output]
  iunfold typedInstruction
  iintro %tid _ HE Hpool HL Hcaptures
  iapply wp_value (show Language.IntoVal (fn.value env).toExpr (fn.value env) from ⟨rfl⟩)
  iframe Hpool HL
  iapply (type_ctx_value tid (fn.value env) (functionOwnership (sig.interp env))).mpr
  iapply function_intro_own fn sig captures body env tid $$ HE Hcaptures

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
