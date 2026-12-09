module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Function.Example.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Conditional.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.LifetimeInclusion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Function.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Let.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Transport.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.FunctionExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.FunctionExample
open Iris Iris.BI Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)
set_option backward.isDefEq.respectTransparency false

private theorem capture_traits : CaptureContext Scope captures :=
  .cons .boolean .nil

private theorem singleton_list (args : Vector Value 1) : args.toList = [args[0]] := by
  have eq : args = Vector.singleton args[0] := by
    apply Vector.ext
    intro i hi
    obtain rfl : i = 0 := by omega
    exact (Vector.getElem_singleton _).symm
  exact congrArg Vector.toList eq

private theorem checked_body (binder : Binder)
    (hygiene : "flag" ∉ Binder.names (binder :: [.named "return", .named "arg"])) :
    (closure binder hygiene).BodyValid signature external captures GF := by
  intro env chosen fresh self ret args
  let fn := closure binder hygiene
  let fp := signature.interp env
  let p := (env.resolveVal flag).toExpr
  let r := args[0]
  let branch := Expr.app ret.toExpr [r.toExpr]
  let E := (fp chosen).external fresh ++ external.interp env
  let K := returnCont fresh ret (packedBox (fp chosen).result)
  let result : TypeCtxEntry GF := .hasty r.toExpr (packedBox (fp chosen).result)
  let T := functionSelfInputs binder fp self ++ result :: captures.interp env
  have input : functionInputs (fp chosen) args = [result] := by
    unfold functionInputs
    rw [singleton_list args]
    simp only [fp, CallSignature.interp, signature, functionParams, Vector.toList_map, Types.interp,
      Vector.toList_cast, Vector.toList_append]
    rfl
  have code : fn.instantiate env self ret args = .case p [branch, branch] := by
    have argFixed := subst_eq_self_of_closed _ "return" ret.toExpr r.closed (by simp)
    have flagArg := subst_eq_self_of_closed _ "arg" r.toExpr (env.resolveVal flag).closed (by simp)
    have flagRet := subst_eq_self_of_closed _ "return" ret.toExpr (env.resolveVal flag).closed (by simp)
    have applied : (fn.closedBody env).substValues
        (fn.self :: .named fn.ret :: fn.params.toList) [self, ret, r] =
        some (Expr.substBinder binder self.toExpr (.case p [branch, branch])) := by
      simp [fn, closure, FunctionIntro.closedBody, closeCaptures, Expr.substValues, Expr.substList,
        Expr.substBinder, Expr.subst, Expr.substEach, p, branch, argFixed, flagArg, flagRet]
    change ((fn.closedBody env).substValues (fn.self :: .named fn.ret :: fn.params.toList)
      (self :: ret :: args.toList)).getD _ = _
    rw [singleton_list args, applied]
    cases binder with
    | anon => rfl
    | named name =>
      have fixed (v : Value) := subst_eq_self_of_closed _ name self.toExpr v.closed (by simp)
      simp [Expr.substBinder, Expr.subst, Expr.substEach, p, branch, fixed]
  change ⊢ typedBody E [(fresh, [])] [K]
    (functionSelfInputs binder fp self ++ (functionInputs (fp chosen) args ++ captures.interp env)) _
  rw [input, code]
  change ⊢ typedBody E [(fresh, [])] [K] T (.case p [branch, branch])
  have memFlag : .hasty p boolOwnership ∈ T :=
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have takeResult : TypeCtxIncl E [(fresh, [])] T [result] := by
    intro tid q
    iintro _ _ HL HT
    imodintro
    iframe HL
    icases (type_ctx_append tid (functionSelfInputs binder fp self) (result :: captures.interp env)).mp $$
      HT with ⟨_, Hrest⟩
    iunfold typeCtx at Hrest
    icases Hrest with ⟨Hr, _⟩
    iunfold typeCtx
    iframe Hr
    iunfold typeCtx
    itrivial
  have jump := typed_body_jump E [K] K (Vector.singleton r) List.mem_cons_self
  have step : ⊢ typedBody E [(fresh, [])] [K] T branch :=
    jump.trans (typed_body_tctx_incl E [(fresh, [])] [K] takeResult branch)
  iapply type_if E [(fresh, [])] [K] T p branch branch memFlag $$ [] []
  · exact step
  · exact step

theorem named_intro : (namedClosure.instruction signature external locals captures).Valid GF :=
  namedClosure.valid signature capture_traits (checked_body _ _)

theorem anonymous_intro : (anonymousClosure.instruction signature external locals captures).Valid GF :=
  anonymousClosure.valid signature capture_traits (checked_body _ _)

private def lift : Substitution Scope InCall := Substitution.weakenVal
private def callSig : CallSignature InCall 1 1 := signature.subst lift
private def callE : Edges InCall := external.replace lift
private def callL : LocalLifetimes InCall := locals.replace lift
private def callT : Resources InCall :=
  [.hasty site.callee callSig.type, argumentInput.subst lift]
private def callRet : Continuation InCall := receiverContract.subst lift

private theorem caller : (BodyJudgment.mk callE callL [callRet] callT site.code).Valid GF := by
  apply OpenSort.call (rest := []) callSig site [loan.replace lift] callRet.demand
  · exact List.mem_cons_self
  · intro env κ mem
    have eq := List.mem_singleton.mp mem
    subst κ
    apply lctx_lft_alive_local _ _ _ []
    · exact List.mem_cons_self
    · simp
  · intro env fresh
    let l := env.resolveLft (loan.replace lift)
    let p := env.resolveLft (parent.replace lift)
    have selection : site.selected.map env.resolveLft = Vector.singleton l := by
      apply Vector.toList_inj.mp
      rw [Vector.toList_map]
      rfl
    have needed : (callSig.interp env (site.selected.map env.resolveLft)).external fresh =
        [(l, p), (fresh, l), (fresh, l)] := by
      rw [selection]
      simp only [callSig, CallSignature.subst, signature, Types.subst, CallSignature.interp,
        functionParams, Types.interp, Vector.toList_cast, Vector.toList_append, aggregateRequirements]
      rfl
    rw [needed]
    change ExternalCtxSat (GF := GF) [(fresh, l), (l, p)] [(l, [])] _
    apply external_sat_of_inclusions
    intro edge member
    have available : edge ∈ ([(fresh, l), (l, p)] : ExternalCtx) := by
      simpa [or_comm] using member
    exact OwnedDerivation.lifetime_inclusion_interp _ (fun _ h => h) (.externalEdge available)
  · intro env
    have inputs : callSig.inputs site.selected site.args = [argumentInput.subst lift] := rfl
    rw [inputs]
    intro tid q
    iintro _ _ HL HT
    imodintro
    iframe HL
    have split : typeCtx tid (callT.interp env) =
        iprop(typeCtxEntry tid (Resource.interp env (.hasty site.callee callSig.type)) ∗
          typeCtx tid (Resources.interp env [argumentInput.subst lift])) := rfl
    isimp only [split] at HT
    icases HT with ⟨_, Harg⟩
    have exactInput : Resources.interp env [argumentInput.subst lift] ++ Resources.interp env [] =
        Resources.interp env [argumentInput.subst lift] := rfl
    isimp only [exactInput]
    iexact Harg
  · exact List.mem_cons_self
  · intro env r
    have h : callRet.demand.interp (env.extend (s := .val) r) =
        [TypeCtxEntry.hasty r.toExpr (packedBox ((callSig.specializeResult site.selected).interp env).ty)] := by
      let result := ((callSig.specializeResult site.selected).interp env).ty
      change [TypeCtxEntry.hasty r.toExpr (Shared.OwnedPointer.packedBox result).own] = _
      rw [Shared.OwnedPointer.packedBox_own]
      rfl
    rw [h]
    exact tctx_incl_perm _ _ (.refl _)

private theorem call_binding_interp (env : Env GF Scope) :
    callBinding.interp env = callTail env := by
  have fixed (v : Value) (name : String) (replacement : Expr) :=
    subst_eq_self_of_closed _ name replacement v.closed (by simp)
  simp [callBinding, LetTail.interp, closeCaptures, callTail, endCallCont, endCallBody, endLifetimeExpr,
    Expr.subst, Expr.substEach, Expr.letIn, Binder.names, Binder.name?, fixed]
  rfl

private theorem call_binding_code (env : Env GF InCall) :
    callBinding.code.interp env = site.code.interp env := by
  have fixed (v : Value) (name : String) (replacement : Expr) :=
    subst_eq_self_of_closed _ name replacement v.closed (by simp)
  simp [callBinding, LetTail.code, LetTail.boundCapture, closeCaptures, reindexCaptures, site, CallSite.code,
    Code.interp, callPaths, endCallCont, endCallBody, endLifetimeExpr, Path.interp,
    Expr.subst, Expr.substEach, Expr.letIn, Binder.names, Binder.name?, fixed]
  exact ⟨rfl, rfl, rfl⟩

private theorem checked_call_tail :
    (callBinding.judgment introduction [receiverContract] [argumentInput]).Valid GF := by
  intro env
  have typed := caller.instantiate env
  change ⊢ typedBody (callE.interp env) (callL.interp env) (Continuations.interp [callRet] env)
    (callT.interp env) (callBinding.code.interp env)
  rw [call_binding_code]
  exact typed

theorem named_call_valid : programJudgment.Valid GF :=
  let_result_extract introduction callBinding [receiverContract] callerInput [argumentInput]
    named_intro checked_call_tail fun env =>
      tctx_extract_ctx_perm _ _ (List.Perm.swap
        (Resource.interp env (.hasty (.root flag) .boolean)) (argumentInput.interp env) [])

theorem named_call (env : Env GF Scope) :
    ⊢ typedBody (external.interp env) (locals.interp env) (Continuations.interp [receiverContract] env)
      (callerInput.interp env) (program env) := by
  have typed := named_call_valid.instantiate env
  change ⊢ typedBody _ _ _ _ (.letIn (.named "callee") (namedClosure.code.interp env) (callTail env))
  rw [← call_binding_interp env]
  exact typed

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.FunctionExample
