module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI Lifetime Packed

variable {Γ Δ : List VarSort} {m n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)
set_option backward.isDefEq.respectTransparency false

private theorem map_tail {α β : Type} (f : α → β) (args : Vector α (m + 1)) :
    (args.map f).tail = args.tail.map f := by
  apply Vector.ext
  intro i hi
  simp only [Vector.tail_eq_cast_extract, Vector.getElem_map, Vector.getElem_cast, Vector.getElem_extract]

private theorem select_lookup (env : Env GF Γ) (choices : Vector (LftTerm Γ) m)
    {s : VarSort} (i : Var (lfts Γ m) s) :
    Term.interp env s (Substitution.selectLfts choices i) =
      (env.extendLfts (choices.map env.resolveLft)).lookup i := by
  induction m with
  | zero => cases s <;> rfl
  | succ m ih =>
    cases i with
    | here =>
      simp only [Substitution.selectLfts, Env.extendLfts, Env.extend, Vector.head, Vector.getElem_map]
      rfl
    | there i =>
      change Term.interp env s (Substitution.selectLfts choices.tail i) =
        (env.extendLfts (choices.map env.resolveLft).tail).lookup i
      rw [map_tail]
      exact ih choices.tail i

private theorem env_ext {a b : Env GF Γ}
    (agree : ∀ s (i : Var Γ s), a.lookup i = b.lookup i) : a = b := by
  cases a
  cases b
  exact congrArg (Env.mk (GF := GF) (Γ := Γ)) (funext fun s => funext (agree s))

theorem select_lfts_environment (choices : Vector (LftTerm Γ) m) (env : Env GF Γ) :
    Substitution.environment (Substitution.selectLfts choices) env =
      env.extendLfts (choices.map env.resolveLft) :=
  env_ext (fun _ i => select_lookup env choices i)

theorem call_signature_subst (sig : CallSignature Γ m n) (σ : Substitution Γ Δ)
    (env : Env GF Δ) (selected : Vector Lft m) :
    (sig.subst σ).interp env selected = sig.interp (σ.environment env) selected := by
  simp only [CallSignature.subst, CallSignature.interp, Types.interp_subst, Ty.interp_subst,
    Substitution.environment_liftLfts, Edges.interp_subst]
  congr 1
  funext fresh
  rw [Substitution.environment_lift (b := .lft) _ _ fresh, Substitution.environment_liftLfts]

theorem interp_toList {n : Nat} (tys : Types Γ n) (env : Env GF Γ) :
    (tys.interp env).toList = tys.toList.map (·.interp env) :=
  match tys with
  | .nil => rfl
  | .cons ty rest => by
    rw [Types.interp, Vector.toList_cast, Vector.toList_append, interp_toList rest env]
    rfl
termination_by structural tys

theorem call_signature_inputs (sig : CallSignature Γ m n) (choices : Vector (LftTerm Γ) m)
    (paths : Vector (Path Γ) n) (env : Env GF Γ) :
    (sig.inputs choices paths).interp env =
      callPathInputs (sig.interp env (choices.map env.resolveLft)) (paths.toList.map (Path.interp env)) := by
  have types : ((sig.args.subst (Substitution.selectLfts choices)).interp env).toList =
      (sig.args.interp (env.extendLfts (choices.map env.resolveLft))).toList := by
    rw [Types.interp_subst, select_lfts_environment]
  rw [interp_toList] at types
  simp only [Resources.interp, CallSignature.inputs, callPathInputs, CallSignature.interp, functionParams,
    Vector.toList_map, ← types, List.map_zipWith, List.zipWith_map_left, List.zipWith_map_right, Resource.interp,
    Ty.interp, Shared.OwnedPointer.packedBox_own, Typing.packedBox]

theorem call_signature_result (sig : CallSignature Γ m n) (choices : Vector (LftTerm Γ) m)
    (env : Env GF Γ) :
    ((sig.specializeResult choices).interp env).ty =
      (sig.interp env (choices.map env.resolveLft)).result := by
  unfold CallSignature.specializeResult
  rw [Ty.interp_subst, select_lfts_environment]
  rfl

theorem call_valid {E : Edges Γ} {L : LocalLifetimes Γ} {C : Continuations Γ}
    {T rest : Resources Γ} (sig : CallSignature Γ m n) (site : CallSite Γ m n)
    (lent : List (LftTerm Γ)) (demand : Resources (.val :: Γ))
    (callable : .hasty site.callee sig.type ∈ T)
    (alive : ∀ env : Env GF Γ, ∀ κ ∈ lent.map env.resolveLft,
      LocalLifetimeAlive (GF := GF) (E.interp env) (L.interp env) κ)
    (satisfies : ∀ (env : Env GF Γ) (fresh : Lft),
      ExternalCtxSat (GF := GF) (callExternal (E.interp env) (lent.map env.resolveLft) fresh)
        (L.interp env) ((sig.interp env (site.selected.map env.resolveLft)).external fresh))
    (extract : ∀ env : Env GF Γ, TypeCtxExtractCtx (E.interp env) (L.interp env)
      ((sig.inputs site.selected site.args).interp env) (T.interp env) (rest.interp env))
    (target : ⟨site.target, L, 1, demand⟩ ∈ C)
    (transfer : ∀ (env : Env GF Γ) (r : Value),
      TypeCtxIncl (E.interp env) (L.interp env)
        (.hasty r.toExpr (packedBox ((sig.specializeResult site.selected).interp env).ty) :: rest.interp env)
        (demand.interp (env.extend (s := .val) r))) :
    (BodyJudgment.mk E L C T site.code).Valid GF := by
  intro env
  let fp := sig.interp env
  let selected := site.selected.map env.resolveLft
  let ret := env.resolveVal site.target
  let paths := site.args.toList.map (Path.interp env)
  let out := fun vs : Vector Value 1 => demand.interp (env.extendVals vs)
  have memFn : .hasty (site.callee.interp env) (functionOwnership fp) ∈ T.interp env :=
    List.mem_map.mpr ⟨_, callable, rfl⟩
  have memK : (⟨ret, L.interp env, 1, out⟩ : ContCtxEntry GF) ∈ C.interp env :=
    List.mem_map.mpr ⟨_, target, rfl⟩
  have inputs := extract env
  rw [call_signature_inputs sig site.selected site.args env] at inputs
  have output (r : Value) : TypeCtxIncl (E.interp env) (L.interp env)
      (.hasty r.toExpr (packedBox (fp selected).result) :: rest.interp env) (out (Vector.singleton r)) := by
    have h := transfer env r
    rw [call_signature_result sig site.selected env] at h
    exact h
  exact type_call_with_lifetimes selected (E.interp env) (L.interp env) (C.interp env)
    (T.interp env) (rest.interp env) (site.callee.interp env) paths fp (by simp [paths])
    (lent.map env.resolveLft) ret out memFn (alive env) (satisfies env) inputs memK output

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
