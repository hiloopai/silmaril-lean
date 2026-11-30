module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Defs
import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime

variable {GF : BundledGFunctors}
local bi (IProp GF)

theorem type_init [LRustG GF] [TypeResources GF] (E : CoPset) :
    ⊢ |={E}=> ∃ γa γ,
      letI : TypeG GF := TypeG.withLifetimes γa γ
      iprop(lftCtx ∗ ∃ tid, NonAtomicInvariant.own tid ⊤) := by
  imod recursive_lifetime_ctx_init E with ⟨%γa, %γ, HLft⟩
  imod NonAtomicInvariant.alloc (GF := GF) with ⟨%tid, Htid⟩
  imodintro
  iexists γa, γ
  isplitr [Htid]
  · iunfold lftCtx
    iexact HLft
  · iexists tid
    iexact Htid

theorem wp_rec_one [LRustG GF] (self param : Binder) (body : Expr)
    (closed : body.Closed (Binder.names [self, param])) (arg : Value) (post : Value → IProp GF) :
    (▷ WP (unaryBody self param body arg) {{ post }}) ⊢
      WP (Expr.app (Value.recursive self [param] body closed).toExpr [arg.toExpr]) {{ post }} := by
  letI : Inhabited Heap := ⟨Heap.empty⟩
  let e := Expr.app (Value.recursive self [param] body closed).toExpr [arg.toExpr]
  have base (heap : Heap) : BaseStep.Reducible (e, heap) :=
    ⟨[], unaryBody self param body arg, heap, [], rfl,
      .control (.beta (by simp [toValue_toExpr]) closed rfl)⟩
  refine .trans ?_ (wp_lift_pure_det_step_no_fork (E := ⊤) (s := .NotStuck) ⊤
    (e₁ := e) (e₂ := unaryBody self param body arg)
    (fun heap => EctxLanguage.primStep_reducible_of_baseStep_reducible (base heap)) ?_)
  · iintro H
    iapply step_fupd_intro LawfulSet.subset_refl
    inext
    iintro _
    iexact H
  · intro heap obs result next children prim
    obtain ⟨hobs, head⟩ := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible (base heap) prim
    dsimp [e, Value.toExpr] at head
    cases head with
    | control step =>
      cases step with
      | beta _ _ subst =>
        exact ⟨hobs, rfl, (Option.some.inj subst).symm, rfl⟩

theorem exit_cont [TypeG GF] (κ : Lft) (tid : NaInvPoolName) :
    ⊢ mainCont (GF := GF) κ exitCont tid := by
  unfold mainCont exitCont
  iintro %arg _ _ _
  iapply wp_rec_one .anon .anon (.lit .poison) rfl arg
  inext
  iunfold unaryBody, Expr.substBinder
  iapply wp_value (show Language.IntoVal (Expr.lit .poison) (Value.lit .poison) from ⟨rfl⟩)
  itrivial

theorem typed_main_entry_wp [G : TypeG GF] {main : Value} (typed : TypedMain (GF := GF) main)
    (tid : NaInvPoolName) :
    lftCtx ∗ NonAtomicInvariant.own tid ⊤ ⊢ WP (entry main) {{ _v, ⌜True⌝ }} := by
  iintro ⟨#HLft, Htid⟩
  iapply fupd_wp
  -- The callee is already a value, so inversion of its value WP gives the postcondition.
  ihave Htyped := typed []
  imod (wp_value_fupd (show Language.IntoVal main.toExpr main from ⟨rfl⟩)).mp $$
    (Htyped $$ HLft Htid []) with ⟨Htid, _, Hmain⟩
  · iunfold localCtx
    itrivial
  iunfold mainOwn at Hmain
  icases Hmain with ⟨%self, %ret, %body, %closed, %eq, Hbody⟩
  subst main
  unfold entry
  imodintro
  iapply wp_rec_one
  inext
  -- The actual β-step discharges the later guarding the function ownership.
  iapply fupd_wp
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  have topMask : (↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ topMask $$ Hctx with ⟨%a, Htok, Hend⟩
  let κ : Lft := {a}
  ihave Hlocal : (localCtx (GF := GF) [(κ, [])]) $$ [Htok Hend]
  · iunfold localCtx, localLifetime
    isplitl [Htok Hend]
    · iexists κ
      iframe
      ipureintro
      rfl
    · iunfold localCtx
      itrivial
  imodintro
  ihave Hbody := Hbody $$ %κ %exitCont
  iunfold mainBody at Hbody
  iapply Hbody $$ %tid HLft Htid Hlocal []
  iapply exit_cont

theorem type_soundness [TypePreG GF] {main : Value}
    (typed : ∀ [TypeG GF], TypedMain (GF := GF) main)
    {reached : Config} (reach : Reaches ([entry main], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ e ∈ reached.1, PrimStep.NotStuck (e, reached.2) := by
  have adequateEntry : adequate .NotStuck (entry main) Heap.empty (fun _ _ => True) := by
    apply lrust_adequacy (GF := GF) (post := fun _ => True) ⟨[], by simp [Heap.empty]⟩
    intro inst
    iapply fupd_wp
    imod type_init (GF := GF) ⊤ with ⟨%γa, %γ, HLft, %tid, Htid⟩
    imodintro
    letI G : TypeG GF := TypeG.withLifetimes γa γ
    iapply typed_main_entry_wp (typed := @typed G) tid
    iframe
  exact ⟨adequate_nonracing adequateEntry reach,
    fun e mem => adequateEntry.adequate_not_stuck reached.1 reached.2 e rfl reach mem⟩

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
