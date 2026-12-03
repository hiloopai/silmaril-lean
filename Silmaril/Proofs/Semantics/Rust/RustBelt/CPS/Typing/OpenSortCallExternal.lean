module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.External.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Lifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Transport.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Lifetime Packed
set_option backward.isDefEq.respectTransparency false

variable {Γ Δ : List VarSort} {m n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]

theorem external_sat_interp {E : Edges Γ} {L : LocalLifetimes Γ} {target : Edges Γ}
    (derivation : ExternalSat E L target) (env : Env GF Γ) :
    ExternalCtxSat (GF := GF) (E.interp env) (L.interp env) (target.interp env) := by
  induction derivation with
  | nil => exact elctx_sat_nil _ _
  | cons head _ tail => exact elctx_sat_lft_incl _ _ _ (head.interp env) tail

theorem requirements_interp_subst (req : CallRequirements Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (req.subst σ).interp env = req.interp (σ.environment env) := by
  simp only [CallRequirements.subst, CallRequirements.interp, List.map_map, Function.comp_def,
    Edges.interp_subst, LftTerm.interp_subst]

theorem slots_valid_empty (env : Env GF Γ) : (SlotRequirements.empty : SlotRequirements Γ).Valid env :=
  fun _ _ h => nomatch h

theorem slots_valid_weaken {slots : SlotRequirements Γ} {env : Env GF Γ} (valid : slots.Valid env)
    {b : VarSort} (value : b.denote GF) : (slots.weaken b).Valid (env.extend value) := by
  intro i req defined
  cases i with
  | here => cases defined
  | there i =>
    change (slots i).map (CallRequirements.subst (fun {s} j => Term.var s (.there j))) =
      some req at defined
    cases found : slots i with
    | none => simp [found] at defined
    | some required =>
      simp only [found, Option.map_some, Option.some.injEq] at defined
      subst req
      rw [requirements_interp_subst]
      have weakened : Substitution.environment (fun {s} j => Term.var s (.there j))
          (env.extend value) = env := by
        cases env with
        | mk lookup =>
          exact congrArg (Env.mk (GF := GF) (Γ := Γ)) (funext fun s => funext fun i => by
            cases s <;> rfl)
      rw [weakened]
      exact valid i required found

theorem slots_valid_lift_lfts {slots : SlotRequirements Γ} {env : Env GF Γ} (valid : slots.Valid env)
    (selected : Vector Lft m) : (slots.liftLfts m).Valid (env.extendLfts selected) := by
  induction m with
  | zero => exact valid
  | succ m ih => exact slots_valid_weaken (ih selected.tail) (b := .lft) selected.head

private theorem borrow_interp (κ : LftTerm Γ) (inside : CallRequirements Γ) (env : Env GF Γ) :
    (CallRequirements.borrowed κ inside).interp env =
      ⟨[env.resolveLft κ], Edges.interp env inside.external ++
        (inside.lifetimes.map env.resolveLft).map (env.resolveLft κ, ·)⟩ := by
  simp only [CallRequirements.interp, CallRequirements.borrowed, Edges.interp, List.map_append,
    List.map_map, Function.comp_def, List.map_cons, List.map_nil, Env.resolveLft]

private abbrev TyRequirementsInterp (ty : Ty Γ) (slots : SlotRequirements Γ) (env : Env GF Γ) : Prop :=
  ∀ {required}, ty.callRequirements slots = some required → required.interp env = (ty.interp env).requirements

private abbrev TypesRequirementsInterp (types : Types Γ n) (slots : SlotRequirements Γ) (env : Env GF Γ) : Prop :=
  ∀ {required}, types.callRequirements slots = some required →
    required.interp env = aggregateRequirements (types.interp env).toList

private abbrev ParameterRequirementsInterp (types : Types Γ n) (slots : SlotRequirements Γ)
    (env : Env GF Γ) : Prop :=
  ∀ {parameters}, types.parameterRequirements slots = some parameters → ∀ i,
    CallRequirements.interp (parameters i) env = ((types.interp env).get i).requirements

private theorem cons_parameter_requirements_interp (ty : Ty Γ) (rest : Types Γ n)
    (slots : SlotRequirements Γ) (env : Env GF Γ)
    (ihFirst : TyRequirementsInterp ty slots env) (ihRest : ParameterRequirementsInterp rest slots env) :
    ParameterRequirementsInterp (.cons ty rest) slots env := by
  intro parameters reified i
  cases first : ty.callRequirements slots <;> cases tail : rest.parameterRequirements slots <;>
    simp [Types.parameterRequirements, first, tail] at reified
  subst parameters
  rw [Types.get_interp]
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ihFirst first
  · have tailEq := ihRest tail j
    rw [Types.get_interp] at tailEq
    exact tailEq

private theorem borrow_requirements_interp (κ : LftTerm Γ) (ty : Ty Γ) (slots : SlotRequirements Γ) (env : Env GF Γ)
    (ih : TyRequirementsInterp ty slots env) {required : CallRequirements Γ}
    (reified : (ty.callRequirements slots).map (CallRequirements.borrowed κ) = some required) :
    required.interp env = RecursiveBody.Requirements.mk [env.resolveLft κ]
      ((ty.interp env).requirements.external ++
        (ty.interp env).requirements.lifetimes.map (env.resolveLft κ, ·)) := by
  cases part : ty.callRequirements slots with
  | none => simp [part] at reified
  | some inside =>
    simp only [part, Option.map_some, Option.some.injEq] at reified
    subst required
    rw [borrow_interp, ← ih part]
    rfl

private theorem cons_requirements_interp (ty : Ty Γ) (rest : Types Γ n) (slots : SlotRequirements Γ) (env : Env GF Γ)
    (ihFirst : TyRequirementsInterp ty slots env) (ihRest : TypesRequirementsInterp rest slots env) :
    TypesRequirementsInterp (.cons ty rest) slots env := by
  intro required reified
  cases first : ty.callRequirements slots <;> cases tail : rest.callRequirements slots <;>
    simp [Types.callRequirements, first, tail] at reified
  subst required
  have entries : ((Types.cons ty rest).interp env).toList =
      ty.interp env :: (rest.interp env).toList := by
    rw [Types.interp, Vector.toList_cast, Vector.toList_append]
    rfl
  rw [entries]
  change (CallRequirements.append _ _).interp env =
    ⟨(ty.interp env).requirements.lifetimes ++ (aggregateRequirements (rest.interp env).toList).lifetimes,
     (ty.interp env).requirements.external ++ (aggregateRequirements (rest.interp env).toList).external⟩
  rw [← ihFirst first, ← ihRest tail]
  simp only [CallRequirements.append, CallRequirements.interp, Edges.interp, List.map_append]

theorem ty_call_requirements_interp (ty : Ty Γ) (slots : SlotRequirements Γ) (env : Env GF Γ)
    (valid : slots.Valid env) {required : CallRequirements Γ}
    (reified : ty.callRequirements slots = some required) :
    required.interp env = (ty.interp env).requirements := by
  refine Ty.rec
    (motive_1 := fun _ ty => ∀ slots (env : Env GF _), slots.Valid env → TyRequirementsInterp ty slots env)
    (motive_2 := fun _ _ types => ∀ slots (env : Env GF _), slots.Valid env →
      TypesRequirementsInterp types slots env ∧ ParameterRequirementsInterp types slots env)
    ?var ?bool ?int ?uninit ?owned ?box ?unique ?shared ?product ?sum ?fn ?mu ?muOpen ?nil ?cons
    ty slots env valid reified
  case var => intro _ i _ _ wf required h; exact wf i required h
  case mu =>
    intro _ body guard _ env _ required reified
    change some body.fixedRequirements = some required at reified
    cases reified
    exact RecursiveBody.fixed_requirements_map env.resolveLft body
  case muOpen =>
    intro _ _ body guard types ih slots env wf required reified
    cases found : types.parameterRequirements slots with
    | none => simp [Ty.callRequirements, found] at reified
    | some parameters =>
      simp only [Ty.callRequirements, found, Option.map_some, Option.some.injEq] at reified
      subst required
      exact (ParametricRecursiveBody.fixed_requirements_map env.resolveLft parameters body).trans
        (congrArg (body.mapLifetime env.resolveLft).fixedRequirements
          (funext fun i => (ih slots env wf).2 found i))
  case bool | int | uninit | fn => intros; unfold TyRequirementsInterp; intro _ h; cases h; rfl
  case nil =>
    intro _ _ _ _
    constructor
    · intro _ h; cases h; rfl
    · intro _ _ i; exact Fin.elim0 i
  case owned => intro _ _ _ ih slots env wf _ h; exact ih slots env wf h
  case box => intro _ _ ih slots env wf _ h; exact ih slots env wf h
  case unique | shared =>
    intro _ κ ty ih slots env wf _ h
    exact borrow_requirements_interp κ ty slots env (ih slots env wf) h
  case product | sum => intro _ _ _ ih slots env wf _ h; exact (ih slots env wf).1 h
  case cons =>
    intro _ _ ty rest ihFirst ihRest slots env wf
    exact ⟨cons_requirements_interp ty rest slots env (ihFirst slots env wf) (ihRest slots env wf).1,
      cons_parameter_requirements_interp ty rest slots env (ihFirst slots env wf) (ihRest slots env wf).2⟩

private theorem types_call_requirements_interp (types : Types Γ n) (slots : SlotRequirements Γ) (env : Env GF Γ)
    (valid : slots.Valid env) {required : CallRequirements Γ} (reified : types.callRequirements slots = some required) :
    required.interp env = aggregateRequirements (types.interp env).toList :=
  ty_call_requirements_interp (.product types) slots env valid reified

theorem fresh_call_edges_interp (lent : List (LftTerm Γ)) (env : Env GF Γ) (fresh : Lft) :
    (freshCallEdges lent).interp (env.extend (s := .lft) fresh) =
      (lent.map env.resolveLft).map (fresh, ·) := by
  simp only [freshCallEdges, Edges.interp, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro κ _
  cases κ <;> rfl

private theorem edges_interp_append (first rest : Edges Γ) (env : Env GF Γ) :
    (first ++ rest).interp env = first.interp env ++ rest.interp env := List.map_append

theorem call_external_interp (E : Edges Γ) (lent : List (LftTerm Γ)) (env : Env GF Γ) (fresh : Lft) :
    (freshCallEdges lent ++ E.replace Substitution.weakenLft).interp (env.extend (s := .lft) fresh) =
      callExternal (E.interp env) (lent.map env.resolveLft) fresh := by
  rw [edges_interp_append, fresh_call_edges_interp, Edges.interp_subst, Substitution.environment_weakenLft]
  rfl

private theorem call_edges_interp (requirements : CallRequirements Γ) (env : Env GF Γ) (fresh : Lft) :
    requirements.callEdges.interp (env.extend (s := .lft) fresh) =
      (requirements.interp env).external ++ (requirements.interp env).lifetimes.map (fresh, ·) := by
  simp only [CallRequirements.callEdges, CallRequirements.interp, edges_interp_append,
    fresh_call_edges_interp, Edges.interp_subst, Substitution.environment_weakenLft]

theorem external_syntax_interp (sig : CallSignature Γ m n) (selected : Vector (LftTerm Γ) m)
    {slots : SlotRequirements Γ} {target : Edges (.lft :: Γ)}
    (reified : sig.externalSyntax selected slots = some target)
    (env : Env GF Γ) (valid : slots.Valid env) (fresh : Lft) :
    target.interp (env.extend (s := .lft) fresh) =
      (sig.interp env (selected.map env.resolveLft)).external fresh := by
  cases args : sig.args.callRequirements (slots.liftLfts m) <;>
    cases result : sig.result.callRequirements (slots.liftLfts m) <;>
    simp [CallSignature.externalSyntax, CallSignature.binderExternal, args, result] at reified
  subst target
  rw [Edges.interp_subst, Substitution.environment_lift (b := .lft), Substitution.environment_selectLfts]
  simp only [edges_interp_append, call_edges_interp, CallSignature.interp, functionParams, List.append_assoc]
  have wf := slots_valid_lift_lfts valid (selected.map env.resolveLft)
  rw [types_call_requirements_interp sig.args _ _ wf args, ty_call_requirements_interp sig.result _ _ wf result]

theorem external_certificate_interp {sig : CallSignature Γ m n} {selected : Vector (LftTerm Γ) m}
    {E : Edges Γ} {L : LocalLifetimes Γ} {lent : List (LftTerm Γ)}
    {slots : SlotRequirements Γ} (certificate : sig.ExternalCertificate selected E L lent slots)
    (env : Env GF Γ) (valid : slots.Valid env) (fresh : Lft) :
    ExternalCtxSat (GF := GF) (callExternal (E.interp env) (lent.map env.resolveLft) fresh)
      (L.interp env) ((sig.interp env (selected.map env.resolveLft)).external fresh) := by
  obtain ⟨target, reified, checked⟩ := certificate
  have interpreted := external_sat_interp checked (env.extend (s := .lft) fresh)
  rwa [call_external_interp, LocalLifetimes.interp_subst, Substitution.environment_weakenLft,
    external_syntax_interp sig selected reified env valid fresh] at interpreted

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
