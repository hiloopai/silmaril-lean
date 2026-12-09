module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Example.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.SumCaseExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.SumCaseExample
open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem path_transfer (env : Env GF Scope) (target : Val Scope) (p : Path Scope)
    (ty : Ty Scope) (args : Vector Value 1)
    (evals : ∀ i : Fin 1, evalPath ((#v[p].map (Path.interp env))[i.val]) = some args[i.val]) :
    TypeCtxIncl ([] : ExternalCtx) (locals.interp env)
      (Resources.interp env [.hasty p ty, frame])
      ((receiver target ty).demand.interp (env.extendVals args)) := by
  let v := args[0]
  have pathEval : evalPath (p.interp env) = some v := by
    have evaluated := evals (0 : Fin 1)
    rw [Vector.getElem_map, Vector.getElem_singleton] at evaluated
    exact evaluated
  have valEval : evalPath v.toExpr = some v := by
    cases v <;> exact toValue_toExpr _
  have rebase (tid : NaInvPoolName) :=
    (tctx_hasty_val' tid _ v (ty.interp env).ty.own pathEval).trans
      ((tctx_hasty_val' tid _ v (ty.interp env).ty.own valEval).symm)
  have demandShape : (receiver target ty).demand.interp (env.extendVals args) =
      [.hasty v.toExpr (ty.interp env).ty.own, frame.interp env] := by
    let ext := env.extend (s := .val) v
    change [TypeCtxEntry.hasty v.toExpr ((ty.subst Substitution.weakenVal).interp ext).ty.own,
        (frame.subst Substitution.weakenVal).interp ext] = _
    simp only [Ty.interp_subst, Resource.interp_subst, ext, Substitution.environment_weakenVal]
  rw [demandShape]
  intro tid q
  have converted : typeCtx tid (Resources.interp env [.hasty p ty, frame]) ⊣⊢
      typeCtx tid [.hasty v.toExpr (ty.interp env).ty.own, frame.interp env] :=
    sep_congr (rebase tid) .rfl
  iintro _ _ HL HT
  imodintro
  iframe HL
  iapply converted.mp $$ HT

private theorem jump_to (target : Val Scope) (p : Path Scope) (ty : Ty Scope)
    (member : receiver target ty ∈ continuations) :
    (BodyJudgment.mk [] locals continuations [.hasty p ty, frame] (.jump target #v[p])).Valid GF := by
  apply jump_paths (receiver target ty) #v[p] member
  · intro env i
    change Fin 1 at i
    exact Or.inr ⟨(ty.interp env).ty.own, by
      change .hasty ((#v[p].map (Path.interp env))[i.val]) (ty.interp env).ty.own ∈
        Resources.interp env [.hasty p ty, frame]
      simp only [Vector.getElem_map, Vector.getElem_singleton]
      exact List.mem_cons_self⟩
  · exact fun env args evals => path_transfer env target p ty args evals

private theorem valid_arm {arm : Ty Scope × Expr} (member : arm ∈ site.arms)
    (target : Val Scope) (path : Path Scope) (ty : Ty Scope)
    (targetMember : receiver target ty ∈ continuations)
    (code : ∀ env : Env GF Scope, (site.armCode arm member).interp env =
      (Code.jump target (Vector.singleton path)).interp env) :
    (BodyJudgment.mk [] locals continuations [.hasty path ty, frame] (site.armCode arm member)).Valid GF := by
  intro env
  have typed := (jump_to target path ty targetMember).instantiate env
  change ⊢ typedBody _ _ _ _ ((site.armCode arm member).interp env)
  rw [code env]
  exact typed

private theorem fixed_capture (v : Value) (name : String) (value : Expr) :
    v.toExpr.subst name value = v.toExpr :=
  subst_eq_self_of_closed _ name value v.closed (by simp)

private theorem branches : site.BorrowedArmsValid .unique lifetime [] locals continuations [frame] GF := by
  intro arm member
  change arm ∈ [zeroArm, productArm, wholeArm] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact Or.inl (valid_arm _ zeroTarget payloadPath _ List.mem_cons_self (fun env => by
      simp [site, zeroArm, SumCaseSite.armCode, SumCaseSite.bindings, Code.interp, closeCaptures,
        payloadPath, sumPath, Path.withRoot, Path.interp, Path.rootValue, Expr.subst, Expr.substEach, fixed_capture]
      rfl))
  · exact Or.inl (valid_arm _ productTarget payloadPath _
      (List.mem_cons_of_mem _ List.mem_cons_self) (fun env => by
      simp [site, productArm, SumCaseSite.armCode, SumCaseSite.bindings, Code.interp, closeCaptures,
        payloadPath, sumPath, Path.withRoot, Path.interp, Path.rootValue, Expr.subst, Expr.substEach, fixed_capture]
      rfl))
  · exact Or.inr (valid_arm _ wholeTarget sumPath _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (fun env => by
      simp [site, wholeArm, SumCaseSite.armCode, SumCaseSite.bindings, Code.interp, closeCaptures,
        sumPath, Path.withRoot, Path.interp, Path.rootValue, Expr.subst, Expr.substEach, fixed_capture]
      rfl))

theorem program_valid : program.Valid GF :=
  case_borrowed site .unique lifetime (.swap _ _ []) (.localEntry List.mem_cons_self (by simp)) branches

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.SumCaseExample
