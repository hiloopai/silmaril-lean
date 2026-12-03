module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Call.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Inclusion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI Lifetime Packed

variable {Γ : List VarSort} {m n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]

private theorem path_hasty_interp (path : LayoutPath Γ) (ty : Ty Γ) (env : Env GF Γ) :
    (path.hasty ty).interp env = .hasty (path.interp env) (ty.interp env).ty.own := by
  rcases path with ⟨base, offset⟩
  cases offset <;> rfl

theorem layout_call_inputs (site : LayoutCallSite Γ m n) (sig : CallSignature Γ m n)
    (env : Env GF Γ) :
    (site.inputs sig).interp env =
      callPathInputs (sig.interp env (site.selected.map env.resolveLft))
        (site.args.toList.map (LayoutPath.interp env)) := by
  have types : ((sig.args.subst (Substitution.selectLfts site.selected)).interp env).toList =
      (sig.args.interp (env.extendLfts (site.selected.map env.resolveLft))).toList := by
    rw [Types.interp_subst, Substitution.environment_selectLfts]
  rw [Types.interp_toList] at types
  simp only [LayoutResources.interp, LayoutCallSite.inputs, callPathInputs, CallSignature.interp,
    functionParams, Vector.toList_map, ← types, List.map_zipWith, List.zipWith_map_left,
    List.zipWith_map_right, path_hasty_interp, Ty.interp, Shared.OwnedPointer.packedBox_own, Typing.packedBox]

theorem layout_call_result (site : LayoutCallSite Γ m n) (sig : CallSignature Γ m n)
    (env : Env GF Γ) (r : Value) :
    (site.result sig).interp (env.extend (s := .val) r) =
      .hasty r.toExpr (packedBox (sig.interp env (site.selected.map env.resolveLft)).result) := by
  change TypeCtxEntry.hasty r.toExpr
    (Shared.OwnedPointer.packedBox
      (((sig.specializeResult site.selected).subst Substitution.weakenVal).interp
        (env.extend (s := .val) r)).ty).own = _
  rw [Ty.interp_subst, Substitution.environment_weakenVal, CallSignature.specializeResult_interp]
  exact congrArg (TypeCtxEntry.hasty r.toExpr) (Shared.OwnedPointer.packedBox_own _)

theorem layout_call_valid_at {E : Edges Γ} {L : LocalLifetimes Γ} {C : LayoutContinuations Γ}
    {T rest : LayoutResources Γ} (sig : CallSignature Γ m n) (site : LayoutCallSite Γ m n)
    (lent : List (LftTerm Γ)) (demand : LayoutResources (.val :: Γ))
    (callable : site.callee.hasty sig.type ∈ T)
    (alive : ∀ κ ∈ lent, LifetimeAlive E L κ)
    (env : Env GF Γ)
    (satisfies : ∀ fresh : Lft,
      ExternalCtxSat (GF := GF) (callExternal (E.interp env) (lent.map env.resolveLft) fresh)
        (L.interp env) ((sig.interp env (site.selected.map env.resolveLft)).external fresh))
    (extract : LayoutExtract E L (site.inputs sig) T rest)
    (target : ⟨site.target, L, 1, demand⟩ ∈ C)
    (transfer : LayoutIncl (E.replace Substitution.weakenVal) (L.replace Substitution.weakenVal)
      (site.result sig :: rest.subst Substitution.weakenVal) demand) :
    ⊢ (LayoutBodyJudgment.mk E L C T site.code).at env := by
  let fp := sig.interp env
  let selected := site.selected.map env.resolveLft
  let paths := site.args.toList.map (LayoutPath.interp env)
  let out := fun vs : Vector Value 1 => demand.interp (env.extendVals vs)
  have memFn : .hasty (site.callee.interp env) (functionOwnership fp) ∈ T.interp env := by
    have entry : (site.callee.hasty sig.type).interp env ∈ T.interp env :=
      List.mem_map.mpr ⟨_, callable, rfl⟩
    rw [path_hasty_interp] at entry
    exact entry
  have memK : (⟨env.resolveVal site.target, L.interp env, 1, out⟩ : ContCtxEntry GF) ∈ C.interp env :=
    List.mem_map.mpr ⟨_, target, rfl⟩
  have live : ∀ κ ∈ lent.map env.resolveLft,
      LocalLifetimeAlive (GF := GF) (E.interp env) (L.interp env) κ := by
    intro κ mem
    obtain ⟨term, member, rfl⟩ := List.mem_map.mp mem
    exact (alive term member).interp env
  have inputs := extract.interp env
  rw [layout_call_inputs] at inputs
  have output (r : Value) : TypeCtxIncl (E.interp env) (L.interp env)
      (.hasty r.toExpr (packedBox (fp selected).result) :: rest.interp env) (out (Vector.singleton r)) := by
    let extended := env.extend (s := .val) r
    have checked := transfer.interp extended
    change TypeCtxIncl _ _
      ((site.result sig).interp extended :: (rest.subst Substitution.weakenVal).interp extended)
      (demand.interp extended) at checked
    have weaken : Substitution.weakenVal.environment extended = env :=
      Substitution.environment_weakenVal env r
    have resultEq : (site.result sig).interp extended =
        .hasty r.toExpr (packedBox (fp selected).result) :=
      layout_call_result site sig env r
    have targetEq : out (Vector.singleton r) = demand.interp extended := by
      have head : (Vector.singleton r).head = r := rfl
      change demand.interp (env.extendVals (Vector.singleton r)) = demand.interp (env.extend (s := .val) r)
      simp only [Env.extendVals, head]
      rfl
    rw [targetEq]
    simpa only [Edges.interp_subst, LocalLifetimes.interp_subst, LayoutResources.interp_subst,
      weaken, resultEq] using checked
  exact type_call_with_lifetimes selected (E.interp env) (L.interp env) (C.interp env)
    (T.interp env) (rest.interp env) (site.callee.interp env) paths fp (by simp [paths])
    (lent.map env.resolveLft) (env.resolveVal site.target) out memFn live satisfies inputs memK output

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
