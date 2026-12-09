module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Example.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.LifetimeInclusion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Transport.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.CallExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.CallExample
open Iris Iris.BI Lifetime Packed
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem live (env : Env GF Scope) :
    ∀ κ ∈ [loan].map env.resolveLft,
      LocalLifetimeAlive (GF := GF) (external.interp env) (locals.interp env) κ := by
  intro κ member
  have eq : κ = env.resolveLft loan := List.mem_singleton.mp member
  subst κ
  apply lctx_lft_alive_local _ _ _ []
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · simp

private theorem satisfies (env : Env GF Scope) (fresh : Lft) :
    ExternalCtxSat (GF := GF) (callExternal (external.interp env) ([loan].map env.resolveLft) fresh)
      (locals.interp env) ((signature.interp env (site.selected.map env.resolveLft)).external fresh) := by
  let selected := env.resolveLft loan
  let captured := env.resolveLft outer
  let E := [(fresh, selected), (selected, captured)]
  let L := locals.interp env
  have selection : site.selected.map env.resolveLft = Vector.singleton selected := by
    apply Vector.toList_inj.mp
    rw [Vector.toList_map]
    rfl
  have need : (signature.interp env (site.selected.map env.resolveLft)).external fresh =
      [(selected, captured), (fresh, selected), (fresh, selected)] := by
    rw [selection]
    simp only [CallSignature.interp, signature, functionParams, Types.interp, Vector.toList_cast,
      Vector.toList_append, aggregateRequirements]
    rfl
  rw [need]
  change ExternalCtxSat (GF := GF) E L _
  apply external_sat_of_inclusions
  intro edge member
  have available : edge ∈ E := by simpa [E, or_comm] using member
  exact OwnedDerivation.lifetime_inclusion_interp E (required := E)
    (fun _ h => h) (.externalEdge available)

private theorem extract (env : Env GF Scope) :
    TypeCtxExtractCtx (external.interp env) (locals.interp env)
      ((signature.inputs site.selected site.args).interp env) (source.interp env) (residual.interp env) := by
  apply tctx_extract_ctx_perm
  have inputs : signature.inputs site.selected site.args = [argument] := rfl
  rw [inputs]
  exact ((List.Perm.swap (argument.interp env) (framed.interp env) []).cons (callable.interp env)).trans
    (List.Perm.swap (argument.interp env) (callable.interp env) [framed.interp env])

theorem return_transfer (env : Env GF Scope) (r : Value) :
    TypeCtxIncl (external.interp env) (locals.interp env)
      (.hasty r.toExpr (packedBox ((signature.specializeResult site.selected).interp env).ty) ::
        residual.interp env)
      (demand.interp (env.extend (s := .val) r)) := by
  let result : TypeCtxEntry GF :=
    .hasty r.toExpr (packedBox ((signature.specializeResult site.selected).interp env).ty)
  have toCtx : demand.interp (env.extend (s := .val) r) =
      [callable.interp env, result, framed.interp env] := by
    simp only [demand, Resources.interp, List.map_cons, List.map_nil, Resource.interp, Ty.interp,
      Shared.OwnedPointer.packedBox_own]
    rfl
  rw [toCtx]
  exact tctx_incl_perm _ _ (List.Perm.swap (callable.interp env) result [framed.interp env])

theorem call_valid : callBody.Valid GF :=
  OpenSort.call signature site [loan] demand List.mem_cons_self live satisfies extract
    List.mem_cons_self return_transfer

theorem identity_owns (env : Env GF Scope) (tid : NaInvPoolName) :
    ⊢ functionOwnership (signature.interp env) tid [identity] := by
  let fp := signature.interp env
  let binders : Vector Binder 1 := Vector.singleton (.named "owned")
  have body (chosen : Vector Lft 1) (fresh : Lft) (k : Value) (args : Vector Value 1) :
      ⊢ typedBody ((fp chosen).external fresh) [(fresh, [])]
        [returnCont fresh k (packedBox (fp chosen).result)]
        (functionInputs (fp chosen) args) (functionBody .anon (.named "return") binders identityBody rfl k args) := by
    let r := args[0]
    have single : args = Vector.singleton r := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have values : args.toList = [r] := congrArg Vector.toList single
    have code : functionBody .anon (.named "return") binders identityBody rfl k args =
        .app k.toExpr [r.toExpr] := by
      unfold functionBody
      rw [values]
      have fixed := subst_eq_self_of_closed _ "return" k.toExpr r.closed (by simp)
      simp [identityBody, binders, Expr.substValues, Expr.substList, Expr.substBinder, Expr.subst,
        Expr.substEach, fixed]
    have argument : functionInputs (fp chosen) args = [.hasty r.toExpr (packedBox (fp chosen).result)] := by
      unfold functionInputs
      rw [values]
      simp only [fp, CallSignature.interp, signature, functionParams, Types.interp, Vector.toList_map,
        Vector.toList_cast, Vector.toList_append]
      rfl
    rw [code, argument]
    let target := returnCont fresh k (packedBox (fp chosen).result)
    exact typed_body_jump ((fp chosen).external fresh) [target] target (Vector.singleton r) List.mem_cons_self
  exact function_value_own fp .anon (.named "return") binders identityBody rfl body tid

theorem identity_call_valid : identityCallBody.Valid GF := by
  intro env
  let resources := Resources.interp env [framed, argument]
  have provide : TypeCtxIncl (external.interp env) (locals.interp env) resources (source.interp env) := by
    intro tid q
    iintro _ _ HL HT
    imodintro
    iframe HL
    have shape : typeCtx tid (source.interp env) =
        iprop(typeCtxEntry tid (callable.interp env) ∗ typeCtx tid resources) := rfl
    isimp only [shape]
    iframe HT
    have entry : callable.interp env =
        .hasty identity.toExpr (functionOwnership (signature.interp env)) := rfl
    isimp only [entry]
    have eval : evalPath identity.toExpr = some identity := toValue_toExpr identity
    iapply (tctx_hasty_val' tid identity.toExpr identity (functionOwnership (signature.interp env)) eval).mpr
    iapply identity_owns env tid
  exact (call_valid (GF := GF) env).trans
    (typed_body_tctx_incl (external.interp env) (locals.interp env) (Continuations.interp [continuation] env) provide
      (site.code.interp env))

theorem instantiated_call (k : Value) (p q : Location) (ambient selected : Lft) :
    (identityCallBody.subst (closing k p q ambient selected)).Valid GF :=
  (identity_call_valid (GF := GF)).subst (closing k p q ambient selected)

theorem offset_evaluates (k : Value) (p q : Location) (ambient selected : Lft) :
    let env : Env GF Scope := Substitution.environment (closing k p q ambient selected) Env.empty
    evalPath (site.args[0].interp env) = some (.lit (.loc (p.shift 2))) := rfl

theorem identity_returns (k r : Value) :
    ControlStep (Expr.app identity.toExpr [(endCallCont k).toExpr, r.toExpr])
      (Expr.app (endCallCont k).toExpr [r.toExpr]) := by
  apply ControlStep.beta
  · intro arg member
    rcases List.mem_cons.mp member with rfl | member
    · simp only [toValue_toExpr, Option.isSome_some]
    · obtain rfl := List.mem_singleton.mp member
      simp only [toValue_toExpr, Option.isSome_some]
  · rfl
  · have fixed := subst_eq_self_of_closed _ "return" (endCallCont k).toExpr r.closed (by simp)
    simp [identityBody, Expr.substList, Expr.substBinder, Expr.subst, Expr.substEach, fixed]

theorem end_call_before_target (k r : Value) :
    ControlStep (Expr.app (endCallCont k).toExpr [r.toExpr])
      (Expr.letIn .anon endLifetimeExpr (.app k.toExpr [r.toExpr])) := by
  apply ControlStep.beta
  · intro arg member
    obtain rfl := List.mem_singleton.mp member
    simp only [toValue_toExpr, Option.isSome_some]
  · exact (endCallCont k).closed
  · have fixed := subst_eq_self_of_closed _ "_r" r.toExpr k.closed (by simp)
    simp [endCallBody, endLifetimeExpr, Expr.letIn, Expr.substList, Expr.substBinder, Expr.subst,
      Expr.substEach, Binder.names, Binder.name?, fixed]

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.CallExample
