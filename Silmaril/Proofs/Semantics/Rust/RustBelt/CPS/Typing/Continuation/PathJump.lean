module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing
open Iris Iris.BI Iris.Std Iris.ProgramLogic

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem wp_jump_arguments (k : Value) (done : List Value) {paths : List Expr} {values : List Value}
    (eval : List.Forall₂ (fun p v => evalPath p = some v) paths values) :
    WP (Expr.app k.toExpr ((done ++ values).map Value.toExpr)) {{ _v, ⌜True⌝ }} ⊢
      WP (Expr.app k.toExpr (done.map Value.toExpr ++ paths)) {{ _v, ⌜True⌝ }} := by
  induction eval generalizing done with
  | nil => simp
  | @cons p v paths values evaluation _ ih =>
    let post : Value → IProp GF := fun _ => iprop(⌜True⌝)
    have bind : WP p {{ w, WP (Expr.app k.toExpr (done.map Value.toExpr ++ w.toExpr :: paths)) {{ post }} }} ⊢
        WP (Expr.app k.toExpr (done.map Value.toExpr ++ p :: paths)) {{ post }} :=
      wp_bind (EvContext.fill ([.appR k done paths] : CPS.Context))
    iintro H
    iapply bind
    ihave Heval := wp_eval_path (GF := GF) ⊤ p v evaluation
    iapply wp_wand $$ Heval
    iintro %w %same
    subst w
    have next := ih (done ++ [v])
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append] at next
    isimp only [List.map_append, List.map_cons] at H
    iapply next $$ H

private theorem missing_hasty_evaluation (tid : NaInvPoolName) (T : TypeCtx GF) (p : Expr)
    (own : Ownership GF) (member : .hasty p own ∈ T) (missing : ∀ v : Value, evalPath p ≠ some v) :
    typeCtx tid T ⊢ iprop(False) := by
  induction T with
  | nil => cases member
  | cons entry T ih =>
    simp only [typeCtx]
    iintro ⟨He, HT⟩
    rcases List.mem_cons.mp member with rfl | rest
    · iunfold typeCtxEntry at He
      icases He with ⟨%v, %eval, _⟩
      exact (missing v eval).elim
    · iapply ih rest $$ HT

private theorem ordered_path_evaluations {paths : List Expr} {values : List Value}
    (length : paths.length = values.length)
    (eval : ∀ i (hp : i < paths.length) (hv : i < values.length), evalPath paths[i] = some values[i]) :
    List.Forall₂ (fun p v => evalPath p = some v) paths values := by
  induction paths generalizing values with
  | nil =>
    cases values with
    | nil => exact .nil
    | cons => simp at length
  | cons path more ih =>
    cases values with
    | nil => simp at length
    | cons value rest =>
      exact .cons (eval 0 (by simp) (by simp))
        (ih (Nat.succ.inj length) (fun i hp hv => eval (i + 1) (by simpa using hp) (by simpa using hv)))

private theorem values_are_arguments (values : List Value) :
    List.Forall₂ (fun a v => a.toValue = some v ∨ a = v.toExpr) (values.map Value.toExpr) values := by
  induction values with
  | nil => exact .nil
  | cons v values ih => exact .cons (Or.inr rfl) ih

theorem type_jump_paths (E : ExternalCtx) (C : ContCtx GF) (x : ContCtxEntry GF)
    (paths : Vector Expr x.arity) {T : TypeCtx GF}
    (known : ∀ i : Fin x.arity,
      (∃ v : Value, evalPath paths[i.val] = some v) ∨ (∃ own, .hasty paths[i.val] own ∈ T))
    (member : x ∈ C)
    (inputs : ∀ values : Vector Value x.arity, (∀ i : Fin x.arity, evalPath paths[i.val] = some values[i.val]) →
      TypeCtxIncl E x.lifetimes T (x.inputs values)) :
    ⊢ typedBody E x.lifetimes C T (.app x.continuation.toExpr paths.toList) := by
  classical
  by_cases ready : ∀ i : Fin x.arity, ∃ v : Value, evalPath paths[i.val] = some v
  · let values := Vector.ofFn fun i => (ready i).choose
    have atPosition (i : Fin x.arity) : evalPath paths[i.val] = some values[i.val] := by
      simpa only [values, Vector.getElem_ofFn] using (ready i).choose_spec
    have eval : List.Forall₂ (fun p v => evalPath p = some v) paths.toList values.toList := by
      apply ordered_path_evaluations (by simp)
      intro i hp hv
      rw [Vector.getElem_toList, Vector.getElem_toList]
      exact atPosition ⟨i, by simpa using hp⟩
    have run := type_jump E C x _ values (values_are_arguments values.toList) member (inputs values atPosition)
    have args := wp_jump_arguments (GF := GF) x.continuation [] eval
    simp only [List.nil_append, List.map_nil] at args
    unfold typedBody at run ⊢
    iintro %tid #HLft #HE Hpool HL HC HT
    iapply args
    iapply run $$ %tid HLft HE Hpool HL HC HT
  · obtain ⟨i, missing⟩ := Classical.not_forall.mp ready
    rcases known i with evaluated | ⟨own, found⟩
    · exact (missing evaluated).elim
    · unfold typedBody
      iintro %tid _ _ _ _ _ HT
      have impossible := missing_hasty_evaluation tid T paths[i.val] own found
        (fun v eval => missing ⟨v, eval⟩)
      iapply false_elim
      iapply impossible $$ HT

theorem type_jump_paths_permute (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (x : ContCtxEntry GF)
    (paths : Vector Expr x.arity) {T : TypeCtx GF} (lifetimes : L.Perm x.lifetimes)
    (known : ∀ i : Fin x.arity,
      (∃ v : Value, evalPath paths[i.val] = some v) ∨ (∃ own, .hasty paths[i.val] own ∈ T))
    (member : x ∈ C)
    (inputs : ∀ values : Vector Value x.arity, (∀ i : Fin x.arity, evalPath paths[i.val] = some values[i.val]) →
      TypeCtxIncl E x.lifetimes T (x.inputs values)) :
    ⊢ typedBody E L C T (.app x.continuation.toExpr paths.toList) :=
  (type_jump_paths E C x paths known member inputs).trans
    (typed_body_llctx_permut E lifetimes C T _)

private theorem subst_jump_paths (binder : Binder) (k v : Value) (paths : List Expr) :
    Expr.substBinder binder v.toExpr (.app k.toExpr paths) =
      .app k.toExpr (paths.map (Expr.substBinder binder v.toExpr)) := by
  cases binder with
  | anon => simp [show Expr.substBinder .anon v.toExpr = id from rfl]
  | named name =>
    have fixed := subst_eq_self_of_closed k.toExpr name v.toExpr k.closed (by simp)
    have each : Expr.substEach name v.toExpr paths = paths.map (fun p => p.subst name v.toExpr) := by
      induction paths with
      | nil => rfl
      | cons path rest ih => simp [Expr.substEach, ih]
    simp [Expr.substBinder, Expr.subst, fixed, each]

theorem type_let_jump (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (target : ContCtxEntry GF)
    (T input rest : TypeCtx GF) (output : Value → TypeCtx GF)
    (binder : Binder) (rhs : Expr) (paths : Vector Expr target.arity)
    (closed : (Expr.app target.continuation.toExpr paths.toList).Closed (Binder.names [binder]))
    (instruction : ⊢ typedInstruction E L input rhs output)
    (extract : TypeCtxExtractCtx E L input T rest)
    (lifetimes : L.Perm target.lifetimes) (member : target ∈ C)
    (known : ∀ v (i : Fin target.arity),
      let path := Expr.substBinder binder v.toExpr paths[i.val]
      (∃ w : Value, evalPath path = some w) ∨ (∃ own, .hasty path own ∈ output v ++ rest))
    (inputs : ∀ v (args : Vector Value target.arity),
      (∀ i : Fin target.arity, evalPath (Expr.substBinder binder v.toExpr paths[i.val]) = some args[i.val]) →
      TypeCtxIncl E target.lifetimes (output v ++ rest) (target.inputs args)) :
    ⊢ typedBody E L C T (.letIn binder rhs (.app target.continuation.toExpr paths.toList)) := by
  iapply type_let E L C T rest input output binder rhs _ closed instruction extract
  iintro %v
  isimp only [subst_jump_paths binder target.continuation v paths.toList, ← Vector.toList_map]
  refine type_jump_paths_permute E L C target (paths.map (Expr.substBinder binder v.toExpr)) lifetimes ?_ member ?_
  · simpa only [Vector.getElem_map] using known v
  · simpa only [Vector.getElem_map] using inputs v

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
