module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Equalization.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Equalization.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Lifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Transport.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.EqualizationExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.EqualizationExample
open Iris Iris.BI Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private def specializedSignature : CallSignature ChildScope 2 1 :=
  signature.subst Substitution.weakenLft

private def external : Edges ChildScope := Edges.equalized [] child parentInChild
private def receiverInChild : Continuation ChildScope := receiverContract.subst Substitution.weakenLft
private def callable : Resource ChildScope := .hasty site.callee specializedSignature.type
private def retained : Resources ChildScope := [callable, callerFrame.subst Substitution.weakenLft]

private theorem live (env : Env GF ChildScope) :
    ∀ κ ∈ [parentInChild].map env.resolveLft,
      LocalLifetimeAlive (GF := GF) (external.interp env) (callScope.localLifetimes.interp env) κ := by
  intro κ member
  have eq := List.mem_singleton.mp member
  subst κ
  exact lctx_lft_alive_local _ _ _ [] List.mem_cons_self (by simp)

theorem expected_edges (env : Env GF ChildScope) (fresh : Lft) :
    ((signature.subst Substitution.weakenLft).interp env (site.selected.map env.resolveLft)).external fresh =
      required.interp (env.extend (s := .lft) fresh) := by
  let selected := #v[env.resolveLft parentInChild, env.resolveLft child]
  have selection : site.selected.map env.resolveLft = selected := by
    apply Vector.toList_inj.mp
    rw [Vector.toList_map]
    rfl
  rw [selection, CallSignature.interp_subst]
  simp only [CallSignature.interp, signature, functionParams, Types.interp, Vector.toList_cast,
    Vector.toList_append, aggregateRequirements]
  rfl

private theorem satisfies (env : Env GF ChildScope) (fresh : Lft) :
    ExternalCtxSat (GF := GF) (callExternal (external.interp env) ([parentInChild].map env.resolveLft) fresh)
      (callScope.localLifetimes.interp env)
      ((specializedSignature.interp env (site.selected.map env.resolveLft)).external fresh) := by
  let ext := env.extend (s := .lft) fresh
  let locals := callScope.localLifetimes.replace Substitution.weakenLft
  have member (edge : LftTerm CallEdgeScope × LftTerm CallEdgeScope) (needed : edge ∈ required) :
      edge ∈ callEdges external := by
    let generated : LftTerm CallEdgeScope × LftTerm CallEdgeScope :=
      (.var .here, parentInChild.replace Substitution.weakenLft)
    change edge ∈ [reverseCallEdge, generated, generated] at needed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at needed
    rcases needed with rfl | rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_self
    · exact List.mem_cons_self
  rw [specializedSignature, expected_edges]
  change ExternalCtxSat ((callEdges external).interp ext) (locals.interp ext) (required.interp ext)
  apply external_sat_of_inclusions
  intro edge needed
  obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp needed
  exact (LifetimeIncl.externalEdge (L := locals) (member source sourceMember)).interp ext

private theorem call_inputs (env : Env GF ChildScope) :
    TypeCtxExtractCtx (external.interp env) (callScope.localLifetimes.interp env)
      ((specializedSignature.inputs site.selected site.args).interp env)
      (callScope.input.interp env) (retained.interp env) := by
  apply tctx_extract_ctx_perm
  change List.Perm
    [callable.interp env, Resource.interp env (.hasty site.args[0] (.box (.unique parentInChild .integer))),
      (callerFrame.subst Substitution.weakenLft).interp env]
    [Resource.interp env (.hasty site.args[0] (.box (.unique parentInChild .integer))), callable.interp env,
      (callerFrame.subst Substitution.weakenLft).interp env]
  exact .swap _ _ _

private theorem transfer (env : Env GF ChildScope) (result : Value) :
    TypeCtxIncl (external.interp env) (callScope.localLifetimes.interp env)
      (.hasty result.toExpr (packedBox ((specializedSignature.specializeResult site.selected).interp env).ty) ::
        retained.interp env)
      (receiverInChild.demand.interp (env.extend (s := .val) result)) := by
  let ty := ((specializedSignature.specializeResult site.selected).interp env).ty
  have demandShape : receiverInChild.demand.interp (env.extend (s := .val) result) =
      .hasty result.toExpr (packedBox ty) :: retained.interp env := by
    change TypeCtxEntry.hasty result.toExpr (Shared.OwnedPointer.packedBox ty).own :: _ = _
    rw [Shared.OwnedPointer.packedBox_own]
    rfl
  rw [demandShape]
  exact tctx_incl_perm _ _ (.refl _)

private theorem call_valid : ({ callScope with external := external }).Valid GF := by
  have typed := OpenSort.call (GF := GF) specializedSignature site [parentInChild] receiverInChild.demand
    (T := callScope.input) (C := callScope.continuations) (rest := retained) List.mem_cons_self
    live satisfies call_inputs List.mem_cons_self transfer
  have code : callScope.code = site.code := by
    exact congrArg (fun paths => Code.call (.root (callee.replace Substitution.weakenLft)) paths
      (receiver.replace Substitution.weakenLft))
      (Vector.map_singleton (f := Path.subst (Substitution.weakenLft (Γ := Scope))) (a := .root argument))
  change (BodyJudgment.mk external callScope.localLifetimes callScope.continuations
    callScope.input callScope.code).Valid GF
  rw [code]
  exact typed

theorem program_valid : program.Valid GF :=
  new_lifetime beforeNew [parent] (equalize_lifetime callScope child parentInChild call_valid)

private theorem no_reverse_edge :
    ¬ LifetimeIncl (callEdges []) localsBeforeEqualization reverseCallEdge.1 reverseCallEdge.2 := by
  have distinct : reverseCallEdge.1 ≠ reverseCallEdge.2 := by
    simp [reverseCallEdge, parentInChild, parent, child, Atom.replace, Substitution.weakenLft, Term.var]
  have distinctFresh : reverseCallEdge.1 ≠ .var .here := by
    simp [reverseCallEdge, parentInChild, parent, Atom.replace, Substitution.weakenLft, Term.var]
  have same_by_path {start finish : LftTerm CallEdgeScope} :
      LifetimeIncl (callEdges []) localsBeforeEqualization start finish →
      start = reverseCallEdge.1 → finish = reverseCallEdge.1 := by
    intro path
    induction path with
    | refl => exact id
    | localParent entry member =>
      intro startsAtParent
      obtain first | tail := List.mem_cons.mp entry
      · have head := (Prod.mk.inj first).1
        rw [startsAtParent] at head
        exact False.elim (distinct head)
      · have pair := List.mem_singleton.mp tail
        have empty := (Prod.mk.inj pair).2
        rw [empty] at member
        exact False.elim (List.not_mem_nil member)
    | externalEdge entry =>
      intro startsAtParent
      have head := (Prod.mk.inj (List.mem_singleton.mp entry)).1
      rw [startsAtParent] at head
      exact False.elim (distinctFresh head)
    | trans _ _ first second =>
      exact second ∘ first
  intro path
  have eq := same_by_path path rfl
  exact distinct eq.symm

theorem call_requirements_before_equalization_rejected :
    ¬ ∀ edge ∈ required, LifetimeIncl (callEdges []) localsBeforeEqualization edge.1 edge.2 :=
  fun accepts => no_reverse_edge (accepts reverseCallEdge List.mem_cons_self)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.EqualizationExample
