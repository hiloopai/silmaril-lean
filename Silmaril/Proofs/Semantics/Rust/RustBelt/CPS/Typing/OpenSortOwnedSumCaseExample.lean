module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Owned.Example.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Owned.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.OwnedSumCaseExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.OwnedSumCaseExample
open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem transfer (target : Val Scope) (payload : Ty Scope) (env : Env GF Scope) :
    TypeCtxIncl [] (locals.interp env) ((parts payload).interp env)
      ((receiver target payload).demand.interp (env.extendVals (#v[base].map env.resolveVal))) := by
  let value := env.resolveVal base
  have args : #v[base].map env.resolveVal = #v[value] := Vector.map_singleton
  rw [args]
  -- The demand is rooted at the bound argument. Here that argument is the
  -- case base itself, so its path agrees with the weakened caller path.
  change TypeCtxIncl [] (locals.interp env) ((parts payload).interp env)
    (((parts payload).subst Substitution.weakenVal).interp (env.extend (s := .val) value))
  rw [LayoutResources.interp_subst, Substitution.environment_weakenVal]
  exact tctx_incl_perm _ _ (.refl _)

private theorem jump_to (target : Val Scope) (payload : Ty Scope)
    (member : receiver target payload ∈ continuations) :
    (LayoutBodyJudgment.mk [] locals continuations (parts payload)
      (.jump target (#v[base].map Path.root))).Valid GF :=
  layout_jump_values (receiver target payload) #v[base] member (transfer target payload)

private theorem arm_valid {arm : Ty Scope × Expr} (member : arm ∈ site.arms)
    (target : Val Scope) (targetMember : receiver target arm.1 ∈ continuations)
    (code : ∀ env : Env GF Scope, (site.armCode arm member).interp env =
      (Code.jump target (#v[base].map Path.root)).interp env) :
    (LayoutBodyJudgment.mk [] locals continuations (parts arm.1) (.plain (site.armCode arm member))).Valid GF := by
  intro env
  have typed := (jump_to target arm.1 targetMember).instantiate env
  change ⊢ typedBody _ _ _ _ ((site.armCode arm member).interp env)
  rw [code]
  exact typed

private theorem fixed_capture (v : Value) (name : String) (value : Expr) :
    v.toExpr.subst name value = v.toExpr :=
  subst_eq_self_of_closed _ name value v.closed (by simp)

private theorem branches : site.OwnedArmsValid allocation [] locals continuations [frame] GF := by
  intro arm member
  obtain first | second := List.mem_cons.mp member
  · subst arm
    refine Or.inl (arm_valid _ variableTarget List.mem_cons_self ?_)
    intro env
    simp [site, variableArm, SumCaseSite.armCode, SumCaseSite.bindings, Code.interp, closeCaptures,
      Path.interp, Path.rootValue, Expr.subst, Expr.substEach, fixed_capture]
    rfl
  · obtain rfl := List.mem_singleton.mp second
    refine Or.inl (arm_valid _ fixedTarget (List.mem_cons_of_mem _ List.mem_cons_self) ?_)
    intro env
    simp [site, fixedArm, SumCaseSite.armCode, SumCaseSite.bindings, Code.interp, closeCaptures,
      Path.interp, Path.rootValue, Expr.subst, Expr.substEach, fixed_capture]
    rfl

theorem program_valid : program.Valid GF :=
  case_owned site allocation (.swap _ _ []) branches

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.OwnedSumCaseExample
