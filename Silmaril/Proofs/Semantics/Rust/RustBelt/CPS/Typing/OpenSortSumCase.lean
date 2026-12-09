module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Transport.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI Lifetime Packed

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem lifetime_alive_interp {E : Edges Γ} {L : LocalLifetimes Γ} {κ : LftTerm Γ}
    (alive : LifetimeAlive E L κ) (env : Env GF Γ) :
    LocalLifetimeAlive (GF := GF) (E.interp env) (L.interp env) (env.resolveLft κ) := by
  induction alive with
  | @localEntry κ parents member _ ih =>
    apply lctx_lft_alive_local _ _ (env.resolveLft κ) (parents.map env.resolveLft)
      (List.mem_map.mpr ⟨(κ, parents), member, rfl⟩)
    intro p mem
    obtain ⟨source, available, rfl⟩ := List.mem_map.mp mem
    exact ih source available
  | viaInclusion _ incl ih => exact lctx_lft_alive_incl _ _ ih (incl.interp env)

private theorem subst_each_map (name : String) (value : Expr) (es : List Expr) :
    Expr.substEach name value es = es.map (·.subst name value) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [Expr.substEach, List.map_cons, ih]

private theorem close_case_read (env : Env GF Γ) (captures : List (String × Val Γ))
    (p : Expr) (es : List Expr) :
    closeCaptures env captures (.case (.read .na1 p) es) =
      .case (.read .na1 (closeCaptures env captures p)) (es.map (closeCaptures env captures ·)) := by
  induction captures with
  | nil => simp [closeCaptures]
  | cons binding captures ih =>
    simp only [closeCaptures, List.foldr_cons] at ih ⊢
    simp only [ih, Expr.subst, subst_each_map, List.map_map, Function.comp_def]

private theorem path_root_interp (p : Path Γ) (env : Env GF Γ) (name : String) :
    (p.withRoot name).subst name (env.resolveVal p.rootValue).toExpr = p.interp env := by
  induction p with
  | root =>
    simp [Path.withRoot, Path.rootValue, Path.interp, Env.resolveVal, Expr.subst]
    rfl
  | offset p _ ih => simp only [Path.withRoot, Path.rootValue, Path.interp, Expr.subst, ih]

private theorem path_fixed (p : Path Γ) (env : Env GF Γ) (name : String) (value : Expr) :
    (p.interp env).subst name value = p.interp env := by
  induction p with
  | root a => exact subst_eq_self_of_closed _ name value (env.resolveVal a).closed (by simp)
  | offset p _ ih => simp only [Path.interp, Expr.subst, ih]

private theorem path_captures (p : Path Γ) (env : Env GF Γ)
    (captures : List (String × Val Γ)) :
    closeCaptures env captures (p.interp env) = p.interp env := by
  induction captures with
  | nil => rfl
  | cons a rest ih =>
    change (closeCaptures env rest (p.interp env)).subst a.1 (env.resolveVal a.2).toExpr = _
    rw [ih]
    exact path_fixed p env _ _

theorem sum_case_code (site : SumCaseSite Γ) (env : Env GF Γ) :
    site.code.interp env = .case (.read .na1 (site.path.interp env))
      (site.arms.map fun arm => closeCaptures env site.bindings arm.2) := by
  change closeCaptures env site.bindings (.case (.read .na1 (site.path.withRoot site.rootName))
    (site.arms.map Prod.snd)) = _
  simp only [close_case_read, List.map_map, Function.comp_def]
  rw [SumCaseSite.bindings, closeCaptures_append]
  change Expr.case (.read .na1 (closeCaptures env site.captures
    ((site.path.withRoot site.rootName).subst site.rootName (env.resolveVal site.path.rootValue).toExpr))) _ = _
  rw [path_root_interp, path_captures]

private theorem variants_interp (types : List (Ty Γ)) (env : Env GF Γ) :
    ((Types.ofList types).interp env).toList.map (·.ty) = types.map (fun ty => (ty.interp env).ty) := by
  induction types with
  | nil => rfl
  | cons ty types ih =>
    simp only [Types.ofList, Types.interp, Vector.toList_cast, Vector.toList_append]
    change List.map (·.ty) (ty.interp env :: ((Types.ofList types).interp env).toList) = _
    rw [List.map_cons, ih]
    rfl

theorem sum_of_interp (types : List (Ty Γ)) (env : Env GF Γ) :
    ((Ty.sumOf types).interp env).ty = packedSum (types.map fun ty => (ty.interp env).ty) :=
  congrArg packedSum (variants_interp types env)

private theorem forall₂_map_same {α β γ : Type} (xs : List α) (f : α → β) (g : α → γ)
    {R : β → γ → Prop} (each : ∀ a ∈ xs, R (f a) (g a)) :
    List.Forall₂ R (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    exact .cons (each a List.mem_cons_self) (ih fun b mem => each b (List.mem_cons_of_mem _ mem))

theorem sum_case_variants (site : SumCaseSite Γ) (env : Env GF Γ) :
    (site.sumType.interp env).ty = packedSum (site.arms.map fun arm => (arm.1.interp env).ty) := by
  rw [SumCaseSite.sumType, sum_of_interp, List.map_map]
  rfl

theorem sum_case_check_arms (site : SumCaseSite Γ) (env : Env GF Γ)
    {R : PackedType GF → Expr → Prop}
    (each : ∀ arm ∈ site.arms, R (arm.1.interp env).ty (closeCaptures env site.bindings arm.2)) :
    List.Forall₂ R (site.arms.map fun arm => (arm.1.interp env).ty)
      (site.arms.map fun arm => closeCaptures env site.bindings arm.2) :=
  forall₂_map_same site.arms _ _ each

private noncomputable def refOwn (kind : CaseBorrow) (κ : Lft) (ty : PackedType GF) : Ownership GF :=
  match kind with
  | .unique => uniqOwnership κ ty.own
  | .shared => (sharedRef κ ty).own

private theorem payload_interp (site : SumCaseSite Γ) (kind : CaseBorrow) (κ : LftTerm Γ)
    (ty : Ty Γ) (env : Env GF Γ) :
    (site.payload kind κ ty).interp env =
      .hasty (sumPayloadPath (site.path.interp env)) (refOwn kind (env.resolveLft κ) (ty.interp env).ty) := by
  cases kind <;> rfl

private theorem whole_interp (site : SumCaseSite Γ) (kind : CaseBorrow) (κ : LftTerm Γ)
    (env : Env GF Γ) :
    (site.whole kind κ).interp env = .hasty (site.path.interp env)
      (refOwn kind (env.resolveLft κ) (packedSum (site.arms.map fun a => (a.1.interp env).ty))) := by
  cases kind with
  | unique =>
    change TypeCtxEntry.hasty _ (uniqOwnership _ (site.sumType.interp env).ty.own) = _
    rw [sum_case_variants]
    rfl
  | shared =>
    change TypeCtxEntry.hasty _ (sharedRef _ (site.sumType.interp env).ty).own = _
    rw [sum_case_variants]
    rfl

theorem case_borrowed (site : SumCaseSite Γ) (kind : CaseBorrow) (κ : LftTerm Γ)
    {E : Edges Γ} {L : LocalLifetimes Γ} {C : Continuations Γ} {T frame : Resources Γ}
    (extract : T.Perm (site.whole kind κ :: frame)) (alive : LifetimeAlive E L κ)
    (arms : site.BorrowedArmsValid kind κ E L C frame GF) :
    (BodyJudgment.mk E L C T site.code).Valid GF := by
  intro env
  let p := site.path.interp env
  let k := env.resolveLft κ
  let types := site.arms.map (fun a => (a.1.interp env).ty)
  let es := site.arms.map (fun a => closeCaptures env site.bindings a.2)
  let ext := E.interp env
  let locals := L.interp env
  let cont := C.interp env
  let rest := frame.interp env
  let whole := TypeCtxEntry.hasty p (refOwn kind k (packedSum types))
  have wholeEq : (site.whole kind κ).interp env = whole := whole_interp site kind κ env
  have each : List.Forall₂ (fun ty e =>
      (⊢ typedBody ext locals cont (.hasty (sumPayloadPath p) (refOwn kind k ty) :: rest) e) ∨
      (⊢ typedBody ext locals cont (whole :: rest) e)) types es := by
    apply sum_case_check_arms
    intro arm member
    rcases arms arm member with split | keep
    · left
      rw [← payload_interp site kind κ arm.1 env]
      exact split.instantiate env
    · right
      rw [← wholeEq]
      exact keep.instantiate env
  have typed : ⊢ typedBody ext locals cont (whole :: rest) (.case (.read .na1 p) es) := by
    cases kind with
    | unique => exact type_case_uniq' ext locals cont rest p k types es (lifetime_alive_interp alive env) each
    | shared => exact type_case_shr' ext locals cont rest p k types es (lifetime_alive_interp alive env) each
  have rearranged : TypeCtxIncl ext locals (T.interp env) (whole :: rest) := by
    rw [← wholeEq]
    exact tctx_incl_perm _ _ (extract.map (Resource.interp env))
  change ⊢ typedBody ext locals cont (T.interp env) (site.code.interp env)
  rw [sum_case_code]
  exact typed.trans (typed_body_tctx_incl ext locals cont rearranged _)

theorem case_shared_keep (site : SumCaseSite Γ) (κ : LftTerm Γ)
    {E : Edges Γ} {L : LocalLifetimes Γ} {C : Continuations Γ} {T : Resources Γ}
    (member : site.whole .shared κ ∈ T) (alive : LifetimeAlive E L κ)
    (arms : ∀ arm (member : arm ∈ site.arms),
      (BodyJudgment.mk E L C (site.payload .shared κ arm.1 :: T) (site.armCode arm member)).Valid GF) :
    (BodyJudgment.mk E L C T site.code).Valid GF := by
  intro env
  change ⊢ typedBody (E.interp env) (L.interp env) (C.interp env) (T.interp env) (site.code.interp env)
  rw [sum_case_code]
  apply type_case_shr _ _ _ _ _ (env.resolveLft κ) (site.arms.map fun a => (a.1.interp env).ty) _
  · have source : (site.whole .shared κ).interp env ∈ T.interp env :=
      List.mem_map.mpr ⟨_, member, rfl⟩
    rw [whole_interp] at source
    exact source
  · exact lifetime_alive_interp alive env
  · apply sum_case_check_arms
    intro arm member
    have typed := (arms arm member).instantiate env
    change ⊢ typedBody _ _ _ ((site.payload .shared κ arm.1).interp env :: T.interp env) _
      at typed
    rw [payload_interp] at typed
    exact typed

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
