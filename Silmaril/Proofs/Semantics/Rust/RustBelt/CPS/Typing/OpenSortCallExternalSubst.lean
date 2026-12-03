module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.External.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
set_option backward.isDefEq.respectTransparency false

variable {Γ Δ : List VarSort} {m n : Nat}

private theorem edges_replace_append (first rest : Edges Γ) (σ : Substitution Γ Δ) :
    (first ++ rest).replace σ = first.replace σ ++ rest.replace σ := List.map_append

theorem external_sat_subst {E : Edges Γ} {L : LocalLifetimes Γ} {target : Edges Γ}
    (derivation : ExternalSat E L target) (σ : Substitution Γ Δ) :
    ExternalSat (E.replace σ) (L.replace σ) (target.replace σ) := by
  induction derivation with
  | nil => exact .nil
  | cons edge _ tail => exact .cons (edge.subst σ) tail

private theorem borrow_subst (κ : LftTerm Γ) (inside : CallRequirements Γ) (σ : Substitution Γ Δ) :
    (CallRequirements.borrowed κ inside).subst σ =
      CallRequirements.borrowed (κ.replace σ) (inside.subst σ) := by
  simp only [CallRequirements.borrowed, CallRequirements.subst, Edges.replace,
    List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]

private theorem append_subst (first rest : CallRequirements Γ) (σ : Substitution Γ Δ) :
    (first.append rest).subst σ = (first.subst σ).append (rest.subst σ) := by
  simp only [CallRequirements.append, CallRequirements.subst, edges_replace_append, List.map_append]

private def renameSub (ρ : Renaming Γ Δ) : Substitution Γ Δ :=
  fun {s} i => Term.var s (ρ i)

private abbrev SlotRenaming (source : SlotRequirements Γ) (ρ : Renaming Γ Δ) (target : SlotRequirements Δ) : Prop :=
  ∀ i, target (ρ i) = (source i).map (CallRequirements.subst (renameSub ρ))

private theorem fin_cases_map {α β : Type} {k : Nat} (f : α → β) (head : α) (tail : Fin k → α) :
    (fun i => f (Fin.cases head tail i)) = Fin.cases (f head) (fun i => f (tail i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem requirements_rename (ty : Ty Γ) (source : SlotRequirements Γ) (ρ : Renaming Γ Δ)
    (target : SlotRequirements Δ) (compatible : SlotRenaming source ρ target) :
    (ty.rename ρ).callRequirements target = (ty.callRequirements source).map (CallRequirements.subst (renameSub ρ)) := by
  refine Ty.rec
    (motive_1 := fun Γ ty => ∀ (source : SlotRequirements Γ) (ρ : Renaming Γ Δ),
      SlotRenaming source ρ target →
      (ty.rename ρ).callRequirements target = (ty.callRequirements source).map (CallRequirements.subst (renameSub ρ)))
    (motive_2 := fun Γ _ tys => ∀ (source : SlotRequirements Γ) (ρ : Renaming Γ Δ),
      SlotRenaming source ρ target →
      ((tys.rename ρ).callRequirements target =
        (tys.callRequirements source).map (CallRequirements.subst (renameSub ρ))) ∧
      ((tys.rename ρ).parameterRequirements target =
        (tys.parameterRequirements source).map (fun req i => (req i).subst (renameSub ρ))))
    ?var ?bool ?int ?uninit ?owned ?box ?unique ?shared ?product ?sum ?fn ?mu ?muOpen ?nil ?cons ty source ρ compatible
  case var => intro _ i _ _ valid; exact valid i
  case bool | int | uninit | fn => intros; rfl
  case nil =>
    intros
    exact ⟨rfl, congrArg some (funext fun i => Fin.elim0 i)⟩
  case mu =>
    intro _ body guard source ρ _
    exact congrArg some (RecursiveBody.fixed_requirements_map (Atom.rename ρ) body).symm
  case muOpen =>
    intro _ _ body guard types ih source ρ checked
    have mapped := (ih source ρ checked).2
    cases part : types.parameterRequirements source with
    | none => simp [Ty.rename, Ty.callRequirements, mapped, part]
    | some req =>
      simp only [Ty.rename, Ty.callRequirements, mapped, part, Option.map_some]
      exact congrArg some (ParametricRecursiveBody.fixed_requirements_map (Atom.rename ρ) req body).symm
  case owned => intro _ _ _ ih source ρ valid; exact ih source ρ valid
  case box => intro _ _ ih source ρ valid; exact ih source ρ valid
  case unique | shared =>
    intro _ κ ty ih source ρ valid
    change ((ty.rename ρ).callRequirements target).map (CallRequirements.borrowed (κ.replace (renameSub ρ))) = _
    rw [ih source ρ valid]
    simp only [Ty.callRequirements, Option.map_map, Function.comp_def, borrow_subst]
  case product | sum => intro _ _ _ ih source ρ valid; exact (ih source ρ valid).1
  case cons =>
    intro _ _ ty rest ihFirst ihRest source ρ valid
    constructor
    · cases first : ty.callRequirements source <;> cases tail : rest.callRequirements source <;>
        simp [Types.rename, Types.callRequirements, ihFirst source ρ valid, (ihRest source ρ valid).1,
          first, tail, append_subst]
    · cases first : ty.callRequirements source <;> cases tail : rest.parameterRequirements source <;>
        simp [Types.rename, Types.parameterRequirements, ihFirst source ρ valid, (ihRest source ρ valid).2,
          first, tail, fin_cases_map]

private abbrev TyRequirementsSubst (ty : Ty Γ) (source : SlotRequirements Γ) (σ : Substitution Γ Δ)
    (target : SlotRequirements Δ) : Prop :=
  ∀ {required}, ty.callRequirements source = some required →
    (ty.subst σ).callRequirements target = some (required.subst σ)

private abbrev TypesRequirementsSubst (tys : Types Γ n) (source : SlotRequirements Γ) (σ : Substitution Γ Δ)
    (target : SlotRequirements Δ) : Prop :=
  ∀ {required}, tys.callRequirements source = some required →
    (tys.subst σ).callRequirements target = some (required.subst σ)

private abbrev ParameterRequirementsSubst (tys : Types Γ n) (source : SlotRequirements Γ)
    (σ : Substitution Γ Δ) (target : SlotRequirements Δ) : Prop :=
  ∀ {required}, tys.parameterRequirements source = some required →
    (tys.subst σ).parameterRequirements target = some (fun i => (required i).subst σ)

private theorem cons_parameters_subst (ty : Ty Γ) (rest : Types Γ n)
    (source : SlotRequirements Γ) (σ : Substitution Γ Δ) (target : SlotRequirements Δ)
    (ihFirst : TyRequirementsSubst ty source σ target)
    (ihRest : ParameterRequirementsSubst rest source σ target) :
    ParameterRequirementsSubst (.cons ty rest) source σ target := by
  intro required reified
  cases first : ty.callRequirements source <;> cases tail : rest.parameterRequirements source <;>
    simp [Types.parameterRequirements, first, tail] at reified
  subst required
  simp [Types.subst, Types.parameterRequirements, ihFirst first, ihRest tail, fin_cases_map]

private theorem borrow_requirements_subst (κ : LftTerm Γ) (ty : Ty Γ)
    (source : SlotRequirements Γ) (σ : Substitution Γ Δ) (target : SlotRequirements Δ)
    (ih : TyRequirementsSubst ty source σ target) {required : CallRequirements Γ}
    (reified : (ty.callRequirements source).map (CallRequirements.borrowed κ) = some required) :
    ((ty.subst σ).callRequirements target).map (CallRequirements.borrowed (κ.replace σ)) =
      some (required.subst σ) := by
  cases part : ty.callRequirements source with
  | none => simp [part] at reified
  | some inside =>
    simp only [part, Option.map_some, Option.some.injEq] at reified
    subst required
    rw [ih part, Option.map_some, borrow_subst]

private theorem cons_requirements_subst (ty : Ty Γ) (rest : Types Γ n)
    (source : SlotRequirements Γ) (σ : Substitution Γ Δ) (target : SlotRequirements Δ)
    (ihFirst : TyRequirementsSubst ty source σ target) (ihRest : TypesRequirementsSubst rest source σ target) :
    TypesRequirementsSubst (.cons ty rest) source σ target := by
  intro required reified
  cases first : ty.callRequirements source <;> cases tail : rest.callRequirements source <;>
    simp [Types.callRequirements, first, tail] at reified
  subst required
  simp [Types.subst, Types.callRequirements, ihFirst first, ihRest tail, append_subst]

theorem ty_call_requirements_subst (ty : Ty Γ) {source : SlotRequirements Γ}
    (σ : Substitution Γ Δ) {target : SlotRequirements Δ} (compatible : source.Compatible σ target)
    {required : CallRequirements Γ} (reified : ty.callRequirements source = some required) :
    (ty.subst σ).callRequirements target = some (required.subst σ) := by
  refine Ty.rec (motive_1 := fun Γ ty => ∀ (source : SlotRequirements Γ) (σ : Substitution Γ Δ),
    source.Compatible σ target → TyRequirementsSubst ty source σ target)
    (motive_2 := fun Γ _ types => ∀ (source : SlotRequirements Γ) (σ : Substitution Γ Δ),
      source.Compatible σ target →
      TypesRequirementsSubst types source σ target ∧ ParameterRequirementsSubst types source σ target)
    ?var ?bool ?int ?uninit ?owned ?box ?unique ?shared ?product ?sum ?fn ?mu ?muOpen ?nil ?cons
    ty source σ compatible reified
  case var => intro _ i _ _ checked required h; exact checked i required h
  case mu =>
    intro _ body guard source σ _ required reified
    change some body.fixedRequirements = some required at reified
    cases reified
    exact congrArg some (RecursiveBody.fixed_requirements_map (Atom.replace σ) body).symm
  case muOpen =>
    intro _ _ body guard types ih source σ checked required reified
    cases found : types.parameterRequirements source with
    | none => simp [Ty.callRequirements, found] at reified
    | some parameters =>
      simp only [Ty.callRequirements, found, Option.map_some, Option.some.injEq] at reified
      subst required
      have mapped := (ih source σ checked).2 found
      simp only [Ty.subst, Ty.callRequirements, mapped, Option.map_some]
      exact congrArg some (ParametricRecursiveBody.fixed_requirements_map (Atom.replace σ) parameters body).symm
  case bool | int | uninit | fn => intros; unfold TyRequirementsSubst; intro _ h; cases h; rfl
  case nil =>
    intro _ _ _ _
    constructor
    · intro _ h; cases h; rfl
    · intro _ h; cases h
      exact congrArg some (funext fun i => Fin.elim0 i)
  case owned => intro _ _ _ ih source σ checked _ h; exact ih source σ checked h
  case box => intro _ _ ih source σ checked _ h; exact ih source σ checked h
  case unique | shared =>
    intro _ κ ty ih source σ checked _ h
    exact borrow_requirements_subst κ ty source σ target (ih source σ checked) h
  case product | sum => intro _ _ _ ih source σ checked _ h; exact (ih source σ checked).1 h
  case cons =>
    intro _ _ ty rest ihFirst ihRest source σ checked
    exact ⟨cons_requirements_subst ty rest source σ target (ihFirst source σ checked) (ihRest source σ checked).1,
      cons_parameters_subst ty rest source σ target (ihFirst source σ checked) (ihRest source σ checked).2⟩

private theorem types_call_requirements_subst (tys : Types Γ n) {source : SlotRequirements Γ}
    (σ : Substitution Γ Δ) {target : SlotRequirements Δ} (compatible : source.Compatible σ target)
    {required : CallRequirements Γ} (reified : tys.callRequirements source = some required) :
    (tys.subst σ).callRequirements target = some (required.subst σ) :=
  ty_call_requirements_subst (.product tys) σ compatible reified

theorem slots_compatible_empty (σ : Substitution Γ Δ) :
    (SlotRequirements.empty : SlotRequirements Γ).Compatible σ SlotRequirements.empty :=
  fun _ _ h => nomatch h

private theorem weaken_atom_subst (κ : LftTerm Γ) (σ : Substitution Γ Δ) (b : VarSort := .lft) :
    (κ.replace (renameSub (fun i => Var.there (binder := b) i))).replace (σ.lift b) =
      (κ.replace σ).replace (renameSub (fun i => Var.there (binder := b) i)) := by
  cases κ <;> rfl

private theorem requirements_weaken_subst (requirements : CallRequirements Γ)
    (σ : Substitution Γ Δ) (b : VarSort) :
    (requirements.subst (renameSub (fun i => Var.there (binder := b) i))).subst (σ.lift b) =
      (requirements.subst σ).subst (renameSub (fun i => Var.there (binder := b) i)) := by
  simp only [CallRequirements.subst, Edges.replace, List.map_map, Function.comp_def, weaken_atom_subst]

theorem slots_compatible_weaken {source : SlotRequirements Γ} {target : SlotRequirements Δ}
    {σ : Substitution Γ Δ} (compatible : source.Compatible σ target) (b : VarSort) :
    (source.weaken b).Compatible (σ.lift b) (target.weaken b) := by
  intro i required h
  cases i with
  | here => cases h
  | there i =>
    change (source i).map (CallRequirements.subst (renameSub (fun j => .there j))) = some required at h
    cases found : source i with
    | none => simp [found] at h
    | some req =>
      simp only [found, Option.map_some, Option.some.injEq] at h
      subst required
      have renamed := requirements_rename (σ i) target (fun j => .there j) (target.weaken b) (fun _ => rfl)
      exact renamed.trans (by rw [compatible i req found, Option.map_some, requirements_weaken_subst])

theorem slots_compatible_lift_lfts {source : SlotRequirements Γ} {target : SlotRequirements Δ}
    {σ : Substitution Γ Δ} (compatible : source.Compatible σ target) (m : Nat) :
    (source.liftLfts m).Compatible (σ.liftLfts m) (target.liftLfts m) := by
  induction m with
  | zero => exact compatible
  | succ _ ih => exact slots_compatible_weaken ih .lft

private theorem weaken_lft_atom_subst (κ : LftTerm Γ) (σ : Substitution Γ Δ) :
    (κ.replace Substitution.weakenLft).replace (σ.lift .lft) =
      (κ.replace σ).replace Substitution.weakenLft :=
  weaken_atom_subst κ σ .lft

private theorem weaken_edges_subst (E : Edges Γ) (σ : Substitution Γ Δ) :
    (E.replace Substitution.weakenLft).replace (σ.lift .lft) =
      (E.replace σ).replace Substitution.weakenLft := by
  simp only [Edges.replace, List.map_map, Function.comp_def, weaken_lft_atom_subst]

private theorem weaken_locals_subst (L : LocalLifetimes Γ) (σ : Substitution Γ Δ) :
    (L.replace Substitution.weakenLft).replace (σ.lift .lft) =
      (L.replace σ).replace Substitution.weakenLft := by
  simp only [LocalLifetimes.replace, List.map_map, Function.comp_def, weaken_lft_atom_subst]

private theorem fresh_call_edges_subst (lent : List (LftTerm Γ)) (σ : Substitution Γ Δ) :
    (freshCallEdges lent).replace (σ.lift .lft) = freshCallEdges (lent.map (Atom.replace σ)) := by
  simp only [Edges.replace, freshCallEdges, List.map_map, Function.comp_def, weaken_lft_atom_subst]
  rfl

private theorem call_edges_subst (required : CallRequirements Γ) (σ : Substitution Γ Δ) :
    required.callEdges.replace (σ.lift .lft) = (required.subst σ).callEdges := by
  simp only [CallRequirements.callEdges, CallRequirements.subst, edges_replace_append,
    weaken_edges_subst, fresh_call_edges_subst]

private theorem binder_external_subst (sig : CallSignature Γ m n) (σ : Substitution Γ Δ)
    {source : SlotRequirements Γ} {slots : SlotRequirements Δ} (compatible : source.Compatible σ slots)
    {target : Edges (.lft :: lfts Γ m)} (reified : sig.binderExternal source = some target) :
    (sig.subst σ).binderExternal slots = some (target.replace (Substitution.lift (σ.liftLfts m) .lft)) := by
  cases args : sig.args.callRequirements (source.liftLfts m) <;>
    cases result : sig.result.callRequirements (source.liftLfts m) <;>
    simp [CallSignature.binderExternal, args, result] at reified
  subst target
  have checked := slots_compatible_lift_lfts compatible m
  simp [CallSignature.subst, CallSignature.binderExternal,
    types_call_requirements_subst _ (σ.liftLfts m) checked args,
    ty_call_requirements_subst _ (σ.liftLfts m) checked result, edges_replace_append, call_edges_subst]

private theorem select_renamed (κ : LftTerm (lfts Γ m)) (selected : Vector (LftTerm Γ) (m + 1)) :
    (κ.rename (fun a => .there a)).replace (Substitution.selectLfts selected) =
      κ.replace (Substitution.selectLfts selected.tail) := by
  cases κ <;> rfl

private theorem select_subst (σ : Substitution Γ Δ) (selected : Vector (LftTerm Γ) m)
    (i : Var (lfts Γ m) .lft) :
    ((σ.liftLfts m) i : LftTerm (lfts Δ m)).replace
        (Substitution.selectLfts (selected.map (Atom.replace σ))) =
      ((Substitution.selectLfts selected i : LftTerm Γ)).replace σ := by
  induction m with
  | zero =>
    cases image : (σ i : LftTerm Δ) <;>
      simp only [Substitution.liftLfts, Substitution.selectLfts, Term.var, Atom.replace, image]
  | succ m ih =>
    cases i with
    | here =>
      change (selected.map (Atom.replace σ)).head = selected.head.replace σ
      exact Vector.getElem_map _ (by omega)
    | there i =>
      have tail : (selected.map (Atom.replace (s := .lft) σ)).tail = selected.tail.map (Atom.replace σ) := by
        apply Vector.ext
        intro j hj
        simp only [Vector.tail_eq_cast_extract, Vector.getElem_map, Vector.getElem_cast, Vector.getElem_extract]
      change (Atom.rename (fun a => .there a) ((σ.liftLfts m) i : LftTerm (lfts Δ m))).replace
        (Substitution.selectLfts (selected.map (Atom.replace σ))) = _
      rw [select_renamed, tail]
      exact ih selected.tail i

private theorem select_fresh_subst (σ : Substitution Γ Δ) (selected : Vector (LftTerm Γ) m)
    (atom : LftTerm (.lft :: lfts Γ m)) :
    (atom.replace (Substitution.lift (σ.liftLfts m) .lft)).replace
        (Substitution.lift (Substitution.selectLfts (selected.map (Atom.replace σ))) .lft) =
      (atom.replace (Substitution.lift (Substitution.selectLfts selected) .lft)).replace (σ.lift .lft) := by
  cases atom with
  | literal => rfl
  | var i =>
    cases i with
    | here => rfl
    | there i =>
      let select : Substitution (lfts Δ m) Δ :=
        Substitution.selectLfts (selected.map (Atom.replace σ))
      have step := congrArg (Atom.replace Substitution.weakenLft) (select_subst σ selected i)
      have same : (Atom.rename (fun a => .there a) (((σ.liftLfts m) i) : LftTerm (lfts Δ m))).replace
          (select.lift .lft) =
        ((((σ.liftLfts m) i) : LftTerm (lfts Δ m)).replace select).replace Substitution.weakenLft :=
        weaken_lft_atom_subst _ select
      exact same.trans (step.trans (weaken_lft_atom_subst _ σ).symm)

theorem external_syntax_subst (sig : CallSignature Γ m n) (selected : Vector (LftTerm Γ) m)
    (σ : Substitution Γ Δ) {source : SlotRequirements Γ} {slots : SlotRequirements Δ}
    (compatible : source.Compatible σ slots) {target : Edges (.lft :: Γ)}
    (reified : sig.externalSyntax selected source = some target) :
    (sig.subst σ).externalSyntax (selected.map (Atom.replace σ)) slots =
      some (target.replace (σ.lift .lft)) := by
  cases raw : sig.binderExternal source <;> simp [CallSignature.externalSyntax, raw] at reified
  subst target
  simp only [CallSignature.externalSyntax, binder_external_subst sig σ compatible raw, Option.map_some]
  congr 1
  simp only [Edges.replace, List.map_map, Function.comp_def, select_fresh_subst]

theorem external_certificate_subst {sig : CallSignature Γ m n} {selected : Vector (LftTerm Γ) m}
    {E : Edges Γ} {L : LocalLifetimes Γ} {lent : List (LftTerm Γ)}
    {source : SlotRequirements Γ} {slots : SlotRequirements Δ}
    (certificate : sig.ExternalCertificate selected E L lent source) (σ : Substitution Γ Δ)
    (compatible : source.Compatible σ slots) :
    (sig.subst σ).ExternalCertificate (selected.map (Atom.replace σ)) (E.replace σ) (L.replace σ)
      (lent.map (Atom.replace σ)) slots := by
  obtain ⟨target, reified, checked⟩ := certificate
  refine ⟨_, external_syntax_subst sig selected σ compatible reified, ?_⟩
  simpa only [edges_replace_append, fresh_call_edges_subst, weaken_edges_subst, weaken_locals_subst] using
    external_sat_subst checked (σ.lift .lft)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
