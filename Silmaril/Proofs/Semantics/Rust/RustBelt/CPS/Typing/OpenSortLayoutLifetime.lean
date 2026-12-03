module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Lifetime.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Lifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI Lifetime

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem new_tail_at (body : LayoutBodyJudgment Γ) (parents : List (LftTerm Γ))
    (env : Env GF Γ) (κ : Lft) :
    (body.newLifetimeTail parents).at (env.extend (s := .lft) κ) =
      typedBody (body.external.interp env) ((κ, parents.map env.resolveLft) :: body.localLifetimes.interp env)
        (body.continuations.interp env) (body.input.interp env) (body.code.interp env) := by
  let extended := env.extend (s := .lft) κ
  change typedBody ((body.external.replace Substitution.weakenLft).interp extended)
    ((κ, (parents.map (Atom.replace Substitution.weakenLft)).map extended.resolveLft) ::
      (body.localLifetimes.replace Substitution.weakenLft).interp extended)
    (LayoutContinuations.interp (body.continuations.map (·.subst Substitution.weakenLft)) extended)
    ((body.input.subst Substitution.weakenLft).interp extended)
    ((body.code.subst Substitution.weakenLft).interp extended) = _
  have weaken : Substitution.weakenLft.environment extended = env :=
    Substitution.environment_weakenLft env κ
  simp only [List.map_map, Function.comp_def, LftTerm.interp_subst, Edges.interp_subst,
    LocalLifetimes.interp_subst, LayoutContinuations.interp, LayoutContinuation.interp_subst,
    LayoutResources.interp_subst, LayoutCode.interp_subst, weaken]

theorem layout_new_lifetime (body : LayoutBodyJudgment Γ) (parents : List (LftTerm Γ))
    (tail : (body.newLifetimeTail parents).Valid GF) :
    ({body with code := .newLifetime body.code}).Valid GF := by
  intro env
  let parentLfts := parents.map env.resolveLft
  change ⊢ typedBody (body.external.interp env) (body.localLifetimes.interp env)
    (body.continuations.interp env) (body.input.interp env) (.letIn .anon newLifetimeExpr (body.code.interp env))
  iapply type_newlft_with_atom (body.external.interp env) (body.localLifetimes.interp env)
    (body.continuations.interp env) (body.input.interp env) parentLfts _ (body.code.closed env) $$ []
  iintro %atom
  exact new_tail_at body parents env (lifetimeWithParents parentLfts atom) ▸ tail _

theorem unblock_layout {κ : LftTerm Γ} {T U : LayoutResources Γ}
    (step : UnblockLayout κ T U) (env : Env GF Γ) :
    UnblockTctx (env.resolveLft κ) (T.interp env) (U.interp env) := by
  induction step with
  | nil => exact unblock_tctx_nil _
  | recover path ty _ ih =>
    exact @unblock_tctx_cons_unblock GF _ _ (path.interp env) (ty.interp env).own _ _ ih
  | recoverPlain path ty _ ih =>
    exact @unblock_tctx_cons_unblock GF _ _ (path.interp env) (ty.interp env).ty.own _ _ ih
  | keep entry _ ih =>
    exact @unblock_tctx_cons GF _ _ (entry.interp env) _ _ ih

theorem layout_end_lifetime (body : LayoutBodyJudgment Γ) (κ : LftTerm Γ)
    (parents : List (LftTerm Γ)) {input : LayoutResources Γ}
    (step : UnblockLayout κ input body.input) (tail : body.Valid GF) :
    (body.endLifetime κ parents input).Valid GF :=
  fun env => (tail.instantiate env).trans
    (type_endlft _ _ _ _ _ (env.resolveLft κ) (parents.map env.resolveLft)
      _ (body.code.closed env) (unblock_layout step env))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
