module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Lifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Iris Iris.BI Lifetime

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem environment_weaken_lft (env : Env GF Γ) (κ : Lft) :
    Substitution.environment Substitution.weakenLft (env.extend (s := .lft) κ) = env := by
  cases env with
  | mk lookup =>
    exact congrArg (Env.mk (GF := GF) (Γ := Γ))
      (funext fun s => funext fun i => by cases s <;> rfl)

theorem new_lifetime_tail_at (body : BodyJudgment Γ) (parents : List (LftTerm Γ))
    (env : Env GF Γ) (κ : Lft) :
    (body.newLifetimeTail parents).at (env.extend (s := .lft) κ) =
      typedBody (body.external.interp env) ((κ, parents.map env.resolveLft) :: body.localLifetimes.interp env)
        (body.continuations.interp env) (body.input.interp env) (body.code.interp env) := by
  let ext := env.extend (s := .lft) κ
  change typedBody (Edges.interp ext (body.external.replace Substitution.weakenLft))
    ((κ, (parents.map (Atom.replace Substitution.weakenLft)).map ext.resolveLft) ::
      (body.localLifetimes.replace Substitution.weakenLft).interp ext)
    ((body.continuations.subst Substitution.weakenLft).interp ext)
    ((body.input.subst Substitution.weakenLft).interp ext)
    ((body.code.subst Substitution.weakenLft).interp ext) = _
  have weaken : Substitution.weakenLft.environment ext = env := environment_weaken_lft env κ
  simp only [List.map_map, Function.comp_def, LftTerm.interp_subst, Edges.interp_subst,
    LocalLifetimes.interp_subst, Continuations.interp_subst, Resources.interp_subst, Code.interp_subst, weaken]

theorem new_lifetime (body : BodyJudgment Γ) (parents : List (LftTerm Γ))
    (tail : (body.newLifetimeTail parents).Valid GF) :
    ({ body with code := .newLifetime body.code }).Valid GF := by
  intro env
  let parentLfts := parents.map env.resolveLft
  change ⊢ typedBody (body.external.interp env) (body.localLifetimes.interp env)
    (body.continuations.interp env) (body.input.interp env)
    (.letIn .anon newLifetimeExpr (body.code.interp env))
  iapply type_newlft_with_atom (body.external.interp env) (body.localLifetimes.interp env)
    (body.continuations.interp env) (body.input.interp env) parentLfts _ (body.code.closed env) $$ []
  iintro %a
  exact new_lifetime_tail_at body parents env (lifetimeWithParents parentLfts a) ▸ tail _

theorem unblock_resources {κ : LftTerm Γ} {T U : Resources Γ}
    (step : UnblockResources κ T U) (env : Env GF Γ) :
    UnblockTctx (env.resolveLft κ) (T.interp env) (U.interp env) := by
  induction step with
  | nil => exact unblock_tctx_nil _
  | recover path ty _ ih =>
    exact @unblock_tctx_cons_unblock GF _ _ (path.interp env) (ty.interp env).ty.own _ _ ih
  | keep entry _ ih =>
    exact @unblock_tctx_cons GF _ _ (entry.interp env) _ _ ih

theorem end_lifetime_of_unblock (body : BodyJudgment Γ) (κ : LftTerm Γ)
    (parents : List (LftTerm Γ)) (input : Resources Γ)
    (unblock : ∀ env : Env GF Γ, UnblockTctx (env.resolveLft κ) (input.interp env) (body.input.interp env))
    (tail : body.Valid GF) : (body.endLifetime κ parents input).Valid GF :=
  fun env => (tail.instantiate env).trans
    (type_endlft _ _ _ _ _ (env.resolveLft κ) (parents.map env.resolveLft)
      _ (body.code.closed env) (unblock env))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
