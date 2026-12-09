module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.PathJump.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI Lifetime

variable {Γ Δ : List VarSort} {n m : Nat}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem substitution_environment_liftVals (σ : Substitution Γ Δ) (env : Env GF Δ)
    (args : Vector Value n) :
    Substitution.environment (σ.liftVals n) (env.extendVals args) =
      (σ.environment env).extendVals args := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (Substitution.environment_lift (b := .val) (σ.liftVals n)
      (env.extendVals args.tail) args.head).trans
        (congrArg (fun extended : Env GF (vals Γ n) => extended.extend (s := .val) args.head)
          (ih args.tail))

theorem resolve_val_subst (a : Val Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    env.resolveVal (a.replace σ) = (σ.environment env).resolveVal a := by
  cases a <;> rfl

theorem resources_subst (entries : Resources Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (entries.subst σ).interp env = entries.interp (σ.environment env) :=
  resources_interp_subst entries σ env

theorem continuation_subst (entry : Continuation Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (entry.subst σ).interp env = entry.interp (σ.environment env) := by
  cases entry with
  | mk target entry n demand =>
    simp only [Continuation.subst, Continuation.interp, resolve_val_subst, LocalLifetimes.interp_subst]
    congr 1
    funext args
    rw [resources_subst, substitution_environment_liftVals]

theorem continuations_subst (entries : Continuations Γ) (σ : Substitution Γ Δ)
    (env : Env GF Δ) :
    (entries.subst σ).interp env = entries.interp (σ.environment env) := by
  simp only [Continuations.subst, Continuations.interp, List.map_map, Function.comp_def, continuation_subst]

theorem captures_subst (env : Env GF Δ) (σ : Substitution Γ Δ)
    (captures : List (String × Val Γ)) (expr : Expr) :
    closeCaptures env (reindexCaptures σ captures) expr =
      closeCaptures (σ.environment env) captures expr := by
  induction captures with
  | nil => rfl
  | cons named rest ih =>
    rcases named with ⟨name, a⟩
    simpa only [reindexCaptures, List.map_cons, closeCaptures, List.foldr_cons, resolve_val_subst] using
      congrArg (fun body : Expr => body.subst name ((σ.environment env).resolveVal a).toExpr) ih

theorem code_subst (code : Code Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (code.subst σ).interp env = code.interp (σ.environment env) := by
  induction code with
  | template expr captures closed => exact captures_subst env σ captures expr
  | jump target args =>
    simp only [Code.subst, Code.interp, Vector.toList_map, List.map_map, Function.comp_def,
      resolve_val_subst, Path.interp_subst]
  | call callee args ret =>
    simp only [Code.subst, Code.interp, Vector.toList_map, List.map_map, Function.comp_def,
      resolve_val_subst, Path.interp_subst]
  | letIn rhs tail ih =>
    exact congr (congrArg (Expr.letIn tail.binder) ih) (captures_subst env σ tail.captures tail.body)
  | newLifetime _ ih => exact congrArg (Expr.letIn .anon newLifetimeExpr) ih
  | endLifetime _ ih => exact congrArg (Expr.letIn .anon endLifetimeExpr) ih

theorem captures_closed (env : Env GF Γ) (captures : List (String × Val Γ))
    (expr : Expr) (scope : List String) (closed : expr.Closed (captures.map Prod.fst ++ scope)) :
    (closeCaptures env captures expr).Closed scope := by
  induction captures generalizing scope with
  | nil => exact closed
  | cons named rest ih =>
    rcases named with ⟨name, val⟩
    have tailClosed : expr.Closed (rest.map Prod.fst ++ name :: scope) :=
      closed_weaken expr closed (fun x mem => by
        simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at mem ⊢
        rcases mem with eq | inRest | inScope
        · exact Or.inr (Or.inl eq)
        · exact Or.inl inRest
        · exact Or.inr (Or.inr inScope))
    exact closed_subst _ name _ (closed_weaken _ (env.resolveVal val).closed (by simp))
      (ih (name :: scope) tailClosed)

theorem let_tail_closed (tail : LetTail Γ) (env : Env GF Γ) :
    (tail.interp env).Closed (Binder.names [tail.binder]) :=
  captures_closed env _ _ _ (closed_weaken _ tail.closed
    (fun _ h => List.mem_append.mpr (Or.symm (List.mem_append.mp h))))

private theorem path_closed (env : Env GF Γ) (path : Path Γ) : (path.interp env).Closed [] := by
  induction path with
  | root a => exact (env.resolveVal a).closed
  | offset p k ih => simpa only [Expr.Closed, Path.interp, Expr.isClosed, Bool.and_true] using ih

private theorem args_closed (env : Env GF Γ) (args : List (Path Γ)) :
    Expr.areClosed [] (args.map (Path.interp env)) = true := by
  induction args with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, Expr.areClosed, path_closed env p, ih, Bool.and_true]

theorem code_closed (code : Code Γ) (env : Env GF Γ) : (code.interp env).Closed [] := by
  induction code with
  | template expr captures closed =>
    exact captures_closed env captures expr [] (by simpa only [List.append_nil] using closed)
  | jump target args =>
    simp only [Expr.Closed, Code.interp, Expr.isClosed, (env.resolveVal target).closed,
      args_closed env args.toList, Bool.and_true]
  | call callee args ret =>
    simp only [Expr.Closed, Code.interp, callPaths, Expr.isClosed, Expr.areClosed,
      path_closed env callee, (endCallCont (env.resolveVal ret)).closed,
      args_closed env args.toList, Bool.and_true]
  | letIn rhs tail ih =>
    change ((tail.interp env).isClosed (Binder.names [tail.binder] ++ []) &&
      ((rhs.interp env).isClosed [] && true)) = true
    rw [List.append_nil, let_tail_closed tail env, ih]
    rfl
  | newLifetime _ ih =>
    simpa only [Code.interp, Expr.Closed, Expr.letIn, Expr.isClosed, Expr.areClosed, Binder.names,
      Binder.name?, List.filterMap, List.nil_append, newLifetimeExpr, Bool.and_true] using ih
  | endLifetime _ ih =>
    simpa only [Code.interp, Expr.Closed, Expr.letIn, Expr.isClosed, Expr.areClosed, Binder.names,
      Binder.name?, List.filterMap, List.nil_append, endLifetimeExpr, Bool.and_true] using ih

theorem environment_weaken_val (env : Env GF Γ) (result : Value) :
    Substitution.environment Substitution.weakenVal (env.extend (s := .val) result) = env := by
  cases env with
  | mk lookup =>
    exact congrArg (Env.mk (GF := GF) (Γ := Γ))
      (funext fun s => funext fun i => by cases s <;> rfl)

theorem body_at_subst (j : BodyJudgment Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (j.subst σ).at env = j.at (σ.environment env) := by
  simp only [BodyJudgment.at, BodyJudgment.subst, Edges.interp_subst,
    LocalLifetimes.interp_subst, continuations_subst, resources_subst, code_subst]

theorem instr_at_subst (j : InstructionJudgment Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (j.subst σ).at env = j.at (σ.environment env) := by
  simp only [InstructionJudgment.at, InstructionJudgment.subst, Edges.interp_subst,
    LocalLifetimes.interp_subst, resources_subst, code_subst]
  congr 1
  funext result
  exact congrArg (fun extended => j.output.interp extended)
    (Substitution.environment_lift (b := .val) σ env result)

theorem enter_call_subst (σ : Substitution Γ Δ) (env : Env GF Δ) (selected : Vector Lft m)
    (call : Lft) (ret : Value) (args : Vector Value n) :
    Substitution.environment (σ.liftCall m n) (env.enterCall selected call ret args) =
      (σ.environment env).enterCall selected call ret args := by
  unfold Substitution.liftCall Env.enterCall
  rw [substitution_environment_liftVals,
    Substitution.environment_lift (b := .val) _ _ ret,
    Substitution.environment_lift (b := .lft) _ _ call, Substitution.environment_liftLfts]

theorem jump_paths {E : Edges Γ} {C : Continuations Γ} {T : Resources Γ}
    (target : Continuation Γ) (paths : Vector (Path Γ) target.arity) (member : target ∈ C)
    (known : ∀ (env : Env GF Γ) (i : Fin target.arity),
      let path := (paths.map (Path.interp env))[i.val]
      (∃ v, evalPath path = some v) ∨ (∃ own, .hasty path own ∈ T.interp env))
    (transfer : ∀ (env : Env GF Γ) (args : Vector Value target.arity),
      (∀ i : Fin target.arity, evalPath ((paths.map (Path.interp env))[i.val]) = some args[i.val]) →
      TypeCtxIncl (E.interp env) (target.entry.interp env) (T.interp env)
        (target.demand.interp (env.extendVals args))) :
    (BodyJudgment.mk E target.entry C T (.jump target.target paths)).Valid GF := by
  intro env
  have typed := type_jump_paths (E.interp env) (C.interp env) (target.interp env)
    (paths.map (Path.interp env)) (T := T.interp env)
    (known env) (List.mem_map.mpr ⟨target, member, rfl⟩) (transfer env)
  simpa only [BodyJudgment.at, Continuation.interp, Code.interp, Vector.toList_map] using typed

private theorem args_forall₂ (values : List Value) :
    List.Forall₂ (fun e v => e.toValue = some v ∨ e = v.toExpr) (values.map Value.toExpr) values := by
  induction values with
  | nil => exact .nil
  | cons v rest ih => exact .cons (Or.inr rfl) ih

theorem jump_values {E : Edges Γ} {C : Continuations Γ} {T : Resources Γ}
    (target : Continuation Γ) (values : Vector (Val Γ) target.arity) (member : target ∈ C)
    (transfer : ∀ env : Env GF Γ,
      TypeCtxIncl (E.interp env) (target.entry.interp env) (T.interp env)
        (target.demand.interp (env.extendVals (values.map env.resolveVal)))) :
    (BodyJudgment.mk E target.entry C T (.jump target.target (values.map Path.root))).Valid GF := by
  intro env
  have typed := type_jump (E.interp env) (C.interp env) (target.interp env) _
    (values.map env.resolveVal) (args_forall₂ _) (List.mem_map.mpr ⟨target, member, rfl⟩) (transfer env)
  have argsEq : (values.map Path.root).toList.map (Path.interp env) =
      (values.map env.resolveVal).toList.map Value.toExpr := by
    simp only [Vector.toList_map, List.map_map, Function.comp_def, Path.interp, Env.resolveVal]
    rfl
  change ⊢ typedBody _ _ _ _ (.app _ ((values.map Path.root).toList.map (Path.interp env)))
  rw [argsEq]
  exact typed

/-- Frozen continuation consequence converts the demand on the identical actual
argument vector at the same entry lifetime context. -/
theorem continuation_consequence {E : Edges Γ} {C D : Continuations Γ}
    (target : Val Γ) (entry : LocalLifetimes Γ) (expected offered : Resources (vals Γ n))
    (tail : ∀ env : Env GF Γ, ContCtxIncl (E.interp env) (C.interp env) (D.interp env))
    (inputs : ∀ (env : Env GF Γ) (args : Vector Value n),
      TypeCtxIncl (E.interp env) (entry.interp env)
        (offered.interp (env.extendVals args)) (expected.interp (env.extendVals args))) :
    ∀ env : Env GF Γ, ContCtxIncl (E.interp env)
      (Continuations.interp (⟨target, entry, n, expected⟩ :: C) env)
      (Continuations.interp (⟨target, entry, n, offered⟩ :: D) env) :=
  fun env => cctx_incl_cons_match _ _ _ _ _ (tail env) (inputs env)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
