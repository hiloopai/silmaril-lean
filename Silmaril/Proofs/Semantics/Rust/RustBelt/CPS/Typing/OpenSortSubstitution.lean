module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Substitution.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Lifetime Packed

variable {Γ Δ : List VarSort} {s b : VarSort} {α : Type} {n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]

private theorem atom_interp_replace (a : Atom Γ s α) (f : Var Γ s → Atom Δ s α)
    (source : Var Γ s → α) (target : Var Δ s → α)
    (agrees : ∀ i, (f i).interp target = source i) :
    (a.replace f).interp target = a.interp source := by
  cases a with
  | var i => exact agrees i
  | literal => rfl

private theorem lft_interp_replace (κ : LftTerm Γ) (f : Var Γ .lft → LftTerm Δ)
    (env : Env GF Δ) (source : Env GF Γ)
    (agrees : ∀ i, (f i).interp env.lookup = source.lookup i) :
    env.resolveLft (κ.replace f) = source.resolveLft κ :=
  atom_interp_replace κ f source.lookup env.lookup agrees

private theorem edges_interp_replace (edges : Edges Γ) (f : Var Γ .lft → LftTerm Δ)
    (env : Env GF Δ) (source : Env GF Γ) (agrees : ∀ i, (f i).interp env.lookup = source.lookup i) :
    (edges.replace f).interp env = edges.interp source := by
  simp only [Edges.replace, Edges.interp, List.map_map, Function.comp_def]
  congr 1
  funext edge
  rcases edge with ⟨a, b⟩
  rw [atom_interp_replace a f source.lookup env.lookup agrees, atom_interp_replace b f source.lookup env.lookup agrees]

private theorem recursive_meaning_congr {a b : RecursiveBody Lft} (same : a = b)
    (guardA : a.Guarded) (guardB : b.Guarded) :
    recursiveMeaning (GF := GF) a guardA = recursiveMeaning b guardB := by
  cases same
  rfl

private theorem recursive_interp_replace (body : RecursiveBody (LftTerm Γ)) (guard : body.Guarded)
    (f : Var Γ .lft → LftTerm Δ) (env : Env GF Δ) (source : Env GF Γ)
    (agrees : ∀ i, (f i).interp env.lookup = source.lookup i) :
    recursiveMeaning (GF := GF) ((body.mapLifetime (Atom.replace f)).mapLifetime env.resolveLft)
        (RecursiveBody.mapLifetime_guarded _ (RecursiveBody.mapLifetime_guarded _ guard)) =
      recursiveMeaning (body.mapLifetime source.resolveLft) (RecursiveBody.mapLifetime_guarded _ guard) := by
  apply recursive_meaning_congr
  rw [RecursiveBody.mapLifetime_comp]
  exact congrArg (fun resolve => body.mapLifetime resolve)
    (funext fun κ => lft_interp_replace κ f env source agrees)

private theorem parametric_lifetimes_replace {arity : Nat}
    (body : ParametricRecursiveBody (LftTerm Γ) arity) (f : Var Γ .lft → LftTerm Δ)
    (env : Env GF Δ) (source : Env GF Γ) (agrees : ∀ i, (f i).interp env.lookup = source.lookup i) :
    (body.mapLifetime (Atom.replace f)).mapLifetime env.resolveLft = body.mapLifetime source.resolveLft := by
  rw [ParametricRecursiveBody.mapLifetime_comp]
  exact congrArg (fun resolve => body.mapLifetime resolve)
    (funext fun κ => lft_interp_replace κ f env source agrees)

private theorem recursive_open_meaning_congr {arity : Nat} {a b : ParametricRecursiveBody Lft arity}
    (same : a = b) (guardA : a.Guarded) (guardB : b.Guarded) (parameters : Vector (TypeMeaning GF) arity) :
    recursiveOpenMeaning a guardA parameters = recursiveOpenMeaning b guardB parameters := by
  cases same
  rfl

private theorem environment_ext {a b : Env GF Γ}
    (agree : ∀ s (i : Var Γ s), a.lookup i = b.lookup i) : a = b := by
  cases a
  cases b
  exact congrArg (Env.mk (GF := GF) (Γ := Γ)) (funext fun s => funext (agree s))

theorem renaming_environment_lift (ρ : Renaming Γ Δ) (env : Env GF Δ) (value : b.denote GF) :
    Renaming.environment (ρ.lift b) (env.extend value) = Env.extend (ρ.environment env) value := by
  apply environment_ext
  intro s i
  cases i <;> rfl

theorem renaming_environment_liftLfts (ρ : Renaming Γ Δ) (env : Env GF Δ) (locals : Vector Lft n) :
    Renaming.environment (ρ.liftLfts n) (env.extendLfts locals) =
      Env.extendLfts (ρ.environment env) locals := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (renaming_environment_lift (ρ.liftLfts n) (env.extendLfts locals.tail)
      (b := .lft) locals.head).trans
        (congrArg (fun lifted : Env GF (lfts Γ n) => lifted.extend (s := .lft) locals.head)
          (ih locals.tail))

private theorem lft_interp_rename (κ : LftTerm Γ) (ρ : Renaming Γ Δ) (env : Env GF Δ) :
    env.resolveLft (κ.rename ρ) = (ρ.environment env).resolveLft κ :=
  lft_interp_replace κ (fun i => .var (ρ i)) env (ρ.environment env) (fun _ => rfl)

private theorem edges_interp_rename (edges : Edges Γ) (ρ : Renaming Γ Δ) (env : Env GF Δ) :
    (edges.replace (fun i => .var (ρ i))).interp env = edges.interp (ρ.environment env) :=
  edges_interp_replace edges (fun i => .var (ρ i)) env (ρ.environment env) (fun _ => rfl)

mutual
  theorem ty_interp_rename {Γ Δ : List VarSort} (ty : Ty Γ) (ρ : Renaming Γ Δ) (env : Env GF Δ) :
      (ty.rename ρ).interp env = ty.interp (ρ.environment env) :=
    match ty with
    | .var _ | .boolean | .integer | .uninit _ => rfl
    | .owned _ ty | .box ty => by
      simp only [Ty.rename, Ty.interp, ty_interp_rename ty ρ env]
    | .unique κ ty | .shared κ ty => by
      simp only [Ty.rename, Ty.interp, lft_interp_rename, ty_interp_rename ty ρ env]
    | .product fields | .sum fields => by
      simp only [Ty.rename, Ty.interp, types_interp_rename fields ρ env]
    | .function binders args result declared => by
      simp only [Ty.rename, Ty.interp]
      apply congrArg TypeMeaning.withoutRequirements
      apply congrArg packedFunction
      funext locals
      simp only [types_interp_rename args, ty_interp_rename result, edges_interp_rename,
        renaming_environment_liftLfts]
      congr 1
      funext call
      rw [renaming_environment_lift (ρ.liftLfts binders) (env.extendLfts locals) (b := .lft) call,
        renaming_environment_liftLfts]
    | .recursiveData body guard =>
      recursive_interp_replace body guard (fun i => .var (ρ i)) env
        (ρ.environment env) (fun _ => rfl)
    | .recursiveOpen body guard parameters => by
      simp only [Ty.rename, Ty.interp, types_interp_rename parameters ρ env]
      exact recursive_open_meaning_congr
        (parametric_lifetimes_replace body (fun i => .var (ρ i)) env (ρ.environment env) (fun _ => rfl))
        _ _ _
  termination_by structural ty

  theorem types_interp_rename {Γ Δ : List VarSort} {n : Nat} (types : Types Γ n) (ρ : Renaming Γ Δ) (env : Env GF Δ) :
      (types.rename ρ).interp env = types.interp (ρ.environment env) :=
    match types with
    | .nil => rfl
    | .cons ty rest => by
      simp only [Types.rename, Types.interp, ty_interp_rename ty ρ env, types_interp_rename rest ρ env]
  termination_by structural types
end

private theorem term_interp_rename (s : VarSort) (term : Term Γ s)
    (ρ : Renaming Γ Δ) (env : Env GF Δ) :
    Term.interp env s (Term.rename ρ s term) = Term.interp (ρ.environment env) s term := by
  cases s with
  | val | lft => exact atom_interp_replace term _ _ _ (fun _ => rfl)
  | type => exact ty_interp_rename term ρ env

theorem substitution_environment_single (term : Term Γ b) (env : Env GF Γ) :
    Substitution.environment (Substitution.single term) env = env.extend (Term.interp env b term) := by
  apply environment_ext
  intro s i
  cases i with
  | here => rfl
  | there i => cases s <;> rfl

theorem substitution_environment_lift (σ : Substitution Γ Δ) (env : Env GF Δ)
    (value : b.denote GF) :
    Substitution.environment (σ.lift b) (env.extend value) = Env.extend (σ.environment env) value := by
  apply environment_ext
  intro s i
  cases i with
  | here => cases b <;> rfl
  | there i =>
    change Term.interp (env.extend value) s (Term.rename (fun j => .there j) s (σ i)) =
      Term.interp env s (σ i)
    rw [term_interp_rename]
    rfl

theorem substitution_environment_liftLfts (σ : Substitution Γ Δ) (env : Env GF Δ)
    (locals : Vector Lft n) :
    Substitution.environment (σ.liftLfts n) (env.extendLfts locals) = Env.extendLfts (σ.environment env) locals := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (substitution_environment_lift (σ.liftLfts n) (env.extendLfts locals.tail)
      (b := .lft) locals.head).trans
        (congrArg (fun lifted : Env GF (lfts Γ n) => lifted.extend (s := .lft) locals.head)
          (ih locals.tail))

theorem lft_interp_subst (κ : LftTerm Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    env.resolveLft (κ.replace σ) = (σ.environment env).resolveLft κ :=
  lft_interp_replace κ σ env (σ.environment env) (fun _ => rfl)

theorem edges_interp_subst (edges : Edges Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (edges.replace σ).interp env = edges.interp (σ.environment env) :=
  edges_interp_replace edges σ env (σ.environment env) (fun _ => rfl)

theorem local_lifetimes_interp_subst (locals : LocalLifetimes Γ) (σ : Substitution Γ Δ)
    (env : Env GF Δ) :
    (locals.replace σ).interp env = locals.interp (σ.environment env) := by
  simp only [LocalLifetimes.replace, LocalLifetimes.interp, List.map_map, Function.comp_def]
  congr 1
  funext entry
  rcases entry with ⟨κ, parents⟩
  have agrees (a : LftTerm Γ) :
      (a.replace σ).interp env.lookup = a.interp (σ.environment env).lookup :=
    lft_interp_subst a σ env
  exact Prod.ext (agrees κ) (congrArg (fun f => parents.map f) (funext agrees))

mutual
  theorem ty_interp_subst {Γ Δ : List VarSort} (ty : Ty Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
      (ty.subst σ).interp env = ty.interp (σ.environment env) :=
    match ty with
    | .var _ | .boolean | .integer | .uninit _ => rfl
    | .owned _ ty | .box ty => by
      simp only [Ty.subst, Ty.interp, ty_interp_subst ty σ env]
    | .unique κ ty | .shared κ ty => by
      simp only [Ty.subst, Ty.interp, lft_interp_subst, ty_interp_subst ty σ env]
    | .product fields | .sum fields => by
      simp only [Ty.subst, Ty.interp, types_interp_subst fields σ env]
    | .function binders args result declared => by
      simp only [Ty.subst, Ty.interp]
      apply congrArg TypeMeaning.withoutRequirements
      apply congrArg packedFunction
      funext locals
      simp only [types_interp_subst args, ty_interp_subst result, edges_interp_subst,
        substitution_environment_liftLfts]
      congr 1
      funext call
      rw [substitution_environment_lift (σ.liftLfts binders) (env.extendLfts locals) (b := .lft) call,
        substitution_environment_liftLfts]
    | .recursiveData body guard =>
      recursive_interp_replace body guard σ env (σ.environment env) (fun _ => rfl)
    | .recursiveOpen body guard parameters => by
      simp only [Ty.subst, Ty.interp, types_interp_subst parameters σ env]
      exact recursive_open_meaning_congr
        (parametric_lifetimes_replace body σ env (σ.environment env) (fun _ => rfl)) _ _ _
  termination_by structural ty

  theorem types_interp_subst {Γ Δ : List VarSort} {n : Nat} (types : Types Γ n) (σ : Substitution Γ Δ) (env : Env GF Δ) :
      (types.subst σ).interp env = types.interp (σ.environment env) :=
    match types with
    | .nil => rfl
    | .cons ty rest => by
      simp only [Types.subst, Types.interp, ty_interp_subst ty σ env, types_interp_subst rest σ env]
  termination_by structural types
end

private theorem split_type_environment (env : Env GF (.type :: Γ)) :
    ∃ (ambient : Env GF Γ) (self : TypeMeaning GF), env = ambient.extend (s := .type) self := by
  refine ⟨⟨fun i => env.lookup (.there i)⟩, env.lookup .here, environment_ext ?_⟩
  intro _ i
  cases i <;> rfl

theorem recursive_body_at_subst {arity : Nat} (body : ParametricRecursiveBody (LftTerm Γ) arity)
    (parameters : Types Γ arity) (σ : Substitution Γ Δ) (env : Env GF (.type :: Δ)) :
    recursiveBodyAt (body.mapLifetime (Atom.replace σ)) (parameters.subst σ) env =
      recursiveBodyAt body parameters (Substitution.environment (σ.lift .type) env) := by
  obtain ⟨ambient, self, rfl⟩ := split_type_environment env
  rw [substitution_environment_lift (b := .type) σ ambient self]
  change recursiveBodyMeaning ((body.mapLifetime (Atom.replace σ)).mapLifetime ambient.resolveLft)
      ((parameters.subst σ).interp ambient) self =
    recursiveBodyMeaning (body.mapLifetime (σ.environment ambient).resolveLft)
      (parameters.interp (σ.environment ambient)) self
  rw [types_interp_subst,
    parametric_lifetimes_replace body σ ambient (σ.environment ambient) (fun _ => rfl)]

theorem recursive_body_at_rename {arity : Nat} (body : ParametricRecursiveBody (LftTerm Γ) arity)
    (parameters : Types Γ arity) (ρ : Renaming Γ Δ) (env : Env GF (.type :: Δ)) :
    recursiveBodyAt (body.mapLifetime (Atom.rename ρ)) (parameters.rename ρ) env =
      recursiveBodyAt body parameters (Renaming.environment (ρ.lift .type) env) := by
  obtain ⟨ambient, self, rfl⟩ := split_type_environment env
  rw [renaming_environment_lift (b := .type) ρ ambient self]
  change recursiveBodyMeaning ((body.mapLifetime (Atom.rename ρ)).mapLifetime ambient.resolveLft)
      ((parameters.rename ρ).interp ambient) self =
    recursiveBodyMeaning (body.mapLifetime (ρ.environment ambient).resolveLft)
      (parameters.interp (ρ.environment ambient)) self
  rw [types_interp_rename]
  exact congrArg (fun b => recursiveBodyMeaning b (parameters.interp (ρ.environment ambient)) self)
    (parametric_lifetimes_replace body (fun i => .var (ρ i)) ambient (ρ.environment ambient) (fun _ => rfl))

theorem path_interp_subst (path : Path Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (path.subst σ).interp env = path.interp (σ.environment env) := by
  induction path with
  | root atom => exact congrArg Value.toExpr (atom_interp_replace atom σ _ _ (fun _ => rfl))
  | offset path k ih => simp only [Path.subst, Path.interp, ih]

theorem resource_interp_subst (entry : Resource Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (entry.subst σ).interp env = entry.interp (σ.environment env) := by
  cases entry <;>
    simp only [Resource.subst, Resource.interp, ty_interp_subst, path_interp_subst, lft_interp_subst]

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
