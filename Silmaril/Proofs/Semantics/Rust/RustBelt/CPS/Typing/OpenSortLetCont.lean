module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.LetCont.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI Lifetime

variable {Γ Δ : List VarSort} {n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

set_option backward.isDefEq.respectTransparency false

private theorem environment_ext {a b : Env GF Γ}
    (agree : ∀ s (i : Var Γ s), a.lookup i = b.lookup i) : a = b := by
  cases a
  cases b
  exact congrArg (Env.mk (GF := GF) (Γ := Γ)) (funext fun s => funext (agree s))

private theorem lookup_weakenVals {s : VarSort} (i : Var Γ s) (env : Env GF Γ)
    (args : Vector Value n) : (env.extendVals args).lookup (i.weakenVals n) = env.lookup i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih args.tail

private theorem rec_ambient_env (b : LetCont Γ) (env : Env GF Γ)
    (args : Vector Value b.params.length) (k : Value) :
    Substitution.environment b.recAmbient ((env.extendVals args).extend (s := .val) k) = env := by
  apply environment_ext
  intro s i
  cases s <;> exact lookup_weakenVals i env args

private theorem args_list (args : Vector Value (n + 1)) :
    args.toList = args.head :: args.tail.toList := by
  have nonempty : args.toList ≠ [] := by
    intro h
    have len := Vector.length_toList (xs := args)
    simp [h] at len
  have tail : args.tail.toList = args.toList.tail := by
    rw [Vector.tail_eq_cast_extract, Vector.toList_cast, Vector.toList_extract, List.drop_one]
    exact List.take_of_length_le (by simp [List.length_tail])
  have head : args.toList.head nonempty = args.head := by
    simpa only [List.head_eq_getElem, Vector.head] using
      (Vector.getElem_toList (xs := args) (i := 0) (by simp))
  rw [← head, tail, List.cons_head_tail]

private theorem close_bound_cons (b : Binder) (bs : List Binder) (env : Env GF Γ)
    (args : Vector Value bs.length) (k : Value) (expr : Expr) :
    closeCaptures ((env.extendVals args).extend (s := .val) k) (boundCaptures Γ (b :: bs)) expr =
      Expr.substBinder b k.toExpr (closeCaptures (env.extendVals args) (boundCaptures Γ bs) expr) := by
  have weaken := closeCaptures_reindex Substitution.weakenVal ((env.extendVals args).extend (s := .val) k)
    (boundCaptures Γ bs) expr
  rw [Substitution.environment_weakenVal] at weaken
  cases b with
  | anon => exact weaken
  | named x => exact congrArg (fun body : Expr => body.subst x k.toExpr) weaken

private theorem bound_capture_subst (bs : List Binder) (env : Env GF Γ)
    (args : Vector Value bs.length) (expr : Expr) :
    expr.substValues bs args.toList = some (closeCaptures (env.extendVals args) (boundCaptures Γ bs) expr) := by
  induction bs with
  | nil =>
    have empty : args.toList = [] := List.length_eq_zero_iff.mp Vector.length_toList
    simp only [empty, Expr.substValues, Expr.substList, List.map_nil]
    rfl
  | cons b bs ih =>
    rw [args_list args]
    change (expr.substValues bs args.tail.toList).map (Expr.substBinder b args.head.toExpr) = _
    rw [ih, Env.extendVals, close_bound_cons]
    rfl

private theorem close_letcont (b : LetCont Γ) (env : Env GF Γ) :
    b.code.interp env = .letCont b.name b.params (closeCaptures env b.captures b.recursiveBody)
      (closeCaptures env b.captures b.enclosingBody) := by
  change closeCaptures env b.captures (.letCont b.name b.params b.recursiveBody b.enclosingBody) = _
  generalize h : b.captures = captures
  have fresh := h ▸ b.fresh
  clear h
  induction captures with
  | nil => rfl
  | cons capture rest ih =>
    rcases capture with ⟨x, a⟩
    have contFresh := fresh x List.mem_cons_self
    have bodyFresh : x ∉ Binder.names [.anon, b.name] := by
      cases hn : b.name <;> simp [Binder.names, Binder.name?, hn] at contFresh ⊢
      exact contFresh.1
    have tailFresh : ∀ y ∈ rest.map Prod.fst, y ∉ Binder.names (b.name :: b.params) :=
      fun y mem => fresh y (List.mem_cons_of_mem x mem)
    simp only [closeCaptures, List.foldr_cons] at ih ⊢
    rw [ih tailFresh]
    simp only [Expr.letCont, Expr.letIn, Expr.subst, Expr.substEach, ite_eq_right bodyFresh, ite_eq_right contFresh]

private def paramsVector (b : LetCont Γ) : Vector Binder b.params.length :=
  ⟨b.params.toArray, by simp⟩

private theorem enclosing_code (b : LetCont Γ) (contract : LetCont.Contract Γ b.params.length)
    (E : Edges Γ) (L : LocalLifetimes Γ) (C : Continuations Γ) (T : Resources Γ)
    (env : Env GF Γ) (k : Value) :
    (b.enclosingJudgment contract E L C T).code.interp (env.extend (s := .val) k) =
      Expr.substBinder b.name k.toExpr (closeCaptures env b.captures b.enclosingBody) := by
  change closeCaptures (env.extend (s := .val) k) b.enclosingCaptures b.enclosingBody = _
  unfold LetCont.enclosingCaptures
  rw [closeCaptures_append]
  have ambient := closeCaptures_reindex Substitution.weakenVal (env.extend (s := .val) k) b.captures b.enclosingBody
  rw [Substitution.environment_weakenVal] at ambient
  rw [ambient]
  cases b.name <;> rfl

private theorem recursive_code (b : LetCont Γ) (contract : LetCont.Contract Γ b.params.length)
    (E : Edges Γ) (C : Continuations Γ)
    (env : Env GF Γ) (k : Value) (args : Vector Value b.params.length) :
    (b.recursiveJudgment contract E C).code.interp ((env.extendVals args).extend (s := .val) k) =
      continuationBody b.name (paramsVector b) (closeCaptures env b.captures b.recursiveBody) k args := by
  change closeCaptures ((env.extendVals args).extend (s := .val) k) b.recCaptures b.recursiveBody = _
  unfold LetCont.recCaptures
  rw [closeCaptures_append]
  have ambient := closeCaptures_reindex b.recAmbient ((env.extendVals args).extend (s := .val) k) b.captures b.recursiveBody
  rw [rec_ambient_env b env args k] at ambient
  rw [ambient, close_bound_cons]
  unfold continuationBody
  have params : (paramsVector b).toList = b.params := by simp [paramsVector]
  rw [params]
  change Expr.substBinder b.name k.toExpr _ =
    ((Expr.substValues b.params args.toList _).map (Expr.substBinder b.name k.toExpr)).getD _
  rw [bound_capture_subst b.params env args]
  rfl

private theorem bound_contract {n : Nat} (contract : LetCont.Contract Γ n)
    (σ : Substitution Γ Δ) (env : Env GF Δ) (target : Val Δ) :
    (contract.bind σ target).interp env =
      ⟨env.resolveVal target, contract.entry.interp (σ.environment env), n,
        fun args => contract.demand.interp ((σ.environment env).extendVals args)⟩ := by
  simp only [LetCont.Contract.bind, Continuation.interp, LocalLifetimes.interp_subst,
    Resources.interp_subst, Substitution.environment_liftVals]

private theorem continuations_cons (first : Continuation Γ) (rest : Continuations Γ)
    (env : Env GF Γ) :
    Continuations.interp (first :: rest) env = first.interp env :: rest.interp env := rfl

private theorem resolve_self (env : Env GF Γ) (k : Value) :
    (env.extend (s := .val) k).resolveVal (.var .here) = k := rfl

theorem letcont_valid (b : LetCont Γ) (contract : LetCont.Contract Γ b.params.length)
    {E : Edges Γ} {L : LocalLifetimes Γ} {C : Continuations Γ} {T : Resources Γ}
    (recursive : (b.recursiveJudgment contract E C).Valid GF)
    (enclosing : (b.enclosingJudgment contract E L C T).Valid GF) :
    (BodyJudgment.mk E L C T b.code).Valid GF := by
  intro env
  let cont := closeCaptures env b.captures b.recursiveBody
  let body := closeCaptures env b.captures b.enclosingBody
  have params : (paramsVector b).toList = b.params := by simp [paramsVector]
  have closedCont : cont.Closed (Binder.names (b.name :: (paramsVector b).toList)) := by
    rw [params]
    apply closeCaptures_closed
    exact closed_weaken _ b.recursiveClosed (fun x h => List.mem_append.mpr (Or.symm (List.mem_append.mp h)))
  have closedBody : body.Closed (Binder.names [b.name]) :=
    closeCaptures_closed env _ _ _ (closed_weaken _ b.enclosingClosed
      (fun x h => List.mem_append.mpr (Or.symm (List.mem_append.mp h))))
  change ⊢ typedBody _ _ _ _ (b.code.interp env)
  rw [close_letcont, ← params]
  iapply type_cont (E.interp env) (contract.entry.interp env) (L.interp env) (C.interp env)
    (T.interp env) (fun args => contract.demand.interp (env.extendVals args))
    b.name (paramsVector b) cont body closedCont closedBody $$ [] []
  · iintro %k
    have main := enclosing (env.extend (s := .val) k)
    change ⊢ typedBody _ _ _ _ (Expr.substBinder b.name k.toExpr body)
    rw [← enclosing_code b contract E L C T env k]
    simpa only [BodyJudgment.at, LetCont.enclosingJudgment, Edges.interp_subst, LocalLifetimes.interp_subst,
      continuations_cons, bound_contract, resolve_self,
      Continuations.interp_subst, Resources.interp_subst, Substitution.environment_weakenVal] using main
  · iintro !> %k %args
    have loop := recursive ((env.extendVals args).extend (s := .val) k)
    change ⊢ typedBody _ _ _ _ (continuationBody b.name (paramsVector b) cont k args)
    rw [← recursive_code b contract E C env k args]
    simpa only [BodyJudgment.at, LetCont.recursiveJudgment, Edges.interp_subst, LocalLifetimes.interp_subst,
      continuations_cons, bound_contract, resolve_self,
      Continuations.interp_subst, Resources.interp_subst, Substitution.environment_weakenVal, rec_ambient_env b env args k] using loop

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
