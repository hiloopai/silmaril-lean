module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Lifetime

variable {Γ Δ : List VarSort} {s b : VarSort} {α : Type} {n : Nat}

abbrev Renaming (Γ Δ : List VarSort) := ∀ {s : VarSort}, Var Γ s → Var Δ s

def Renaming.lift (ρ : Renaming Γ Δ) (b : VarSort) : Renaming (b :: Γ) (b :: Δ)
  | _, .here => .here
  | _, .there i => .there (ρ i)

def Renaming.liftLfts (ρ : Renaming Γ Δ) : (k : Nat) → Renaming (lfts Γ k) (lfts Δ k)
  | 0 => ρ
  | k + 1 => Renaming.lift (ρ.liftLfts k) .lft

def Atom.replace (f : Var Γ s → Atom Δ s α) : Atom Γ s α → Atom Δ s α
  | .var i => f i
  | .literal a => .literal a

def Atom.rename (ρ : Renaming Γ Δ) : Atom Γ s α → Atom Δ s α :=
  Atom.replace (fun i => .var (ρ i))

def Edges.replace (f : Var Γ .lft → LftTerm Δ) (edges : Edges Γ) : Edges Δ :=
  edges.map (fun (a, b) => (a.replace f, b.replace f))

def LocalLifetimes.replace (f : Var Γ .lft → LftTerm Δ)
    (locals : LocalLifetimes Γ) : LocalLifetimes Δ :=
  locals.map (fun (κ, parents) => (κ.replace f, parents.map (Atom.replace f)))

mutual
  def Ty.rename {Γ Δ : List VarSort} (ρ : Renaming Γ Δ) (ty : Ty Γ) : Ty Δ :=
    match ty with
    | .var i => .var (ρ i)
    | .boolean => .boolean
    | .integer => .integer
    | .uninit width => .uninit width
    | .owned allocation pointee => .owned allocation (pointee.rename ρ)
    | .box pointee => .box (pointee.rename ρ)
    | .unique κ pointee => .unique (κ.rename ρ) (pointee.rename ρ)
    | .shared κ pointee => .shared (κ.rename ρ) (pointee.rename ρ)
    | .product fields => .product (fields.rename ρ)
    | .sum variants => .sum (variants.rename ρ)
    | .function k args result declared =>
      let lifted : Renaming (lfts Γ k) (lfts Δ k) := ρ.liftLfts k
      .function k (args.rename lifted) (result.rename lifted)
        (declared.replace (fun i => .var (lifted.lift .lft i)))
    | .recursiveData body guard =>
      .recursiveData (body.mapLifetime (Atom.rename ρ)) (RecursiveBody.mapLifetime_guarded _ guard)
    | .recursiveOpen body guard parameters =>
      .recursiveOpen (body.mapLifetime (Atom.rename ρ)) (ParametricRecursiveBody.mapLifetime_guarded _ guard)
        (parameters.rename ρ)

  def Types.rename {Γ Δ : List VarSort} {n : Nat} (ρ : Renaming Γ Δ) (types : Types Γ n) : Types Δ n :=
    match types with
    | .nil => .nil
    | .cons ty rest => .cons (ty.rename ρ) (rest.rename ρ)
end

def Term (Γ : List VarSort) : VarSort → Type
  | .val => Val Γ
  | .lft => LftTerm Γ
  | .type => Ty Γ

def Term.var (s : VarSort) : Var Γ s → Term Γ s :=
  match s with
  | .val => Atom.var
  | .lft => Atom.var
  | .type => Ty.var

def Term.rename (ρ : Renaming Γ Δ) (s : VarSort) : Term Γ s → Term Δ s :=
  match s with
  | .val => Atom.rename ρ
  | .lft => Atom.rename ρ
  | .type => Ty.rename ρ

/-- One simultaneous, sort-preserving substitution. Value slots are
replaced by valuable roots, lifetime slots by lifetime terms and type
slots by arbitrary well-scoped types of the supported grammar. -/
abbrev Substitution (Γ Δ : List VarSort) := ∀ {s : VarSort}, Var Γ s → Term Δ s

/-- Instantiate the nearest binder and leave the surrounding scope intact. -/
def Substitution.single (term : Term Γ b) : Substitution (b :: Γ) Γ
  | _, .here => term
  | s, .there i => Term.var s i

/-- Keep the bound variable and weaken substituted terms into its scope. -/
def Substitution.lift (σ : Substitution Γ Δ) (b : VarSort) : Substitution (b :: Γ) (b :: Δ)
  | _, .here => Term.var b .here
  | s, .there i => Term.rename (fun j => .there j) s (σ i)

def Substitution.liftLfts (σ : Substitution Γ Δ) : (k : Nat) → Substitution (lfts Γ k) (lfts Δ k)
  | 0 => σ
  | k + 1 => Substitution.lift (σ.liftLfts k) .lft

mutual
  def Ty.subst {Γ Δ : List VarSort} (σ : Substitution Γ Δ) (ty : Ty Γ) : Ty Δ :=
    match ty with
    | .var i => σ i
    | .boolean => .boolean
    | .integer => .integer
    | .uninit width => .uninit width
    | .owned allocation pointee => .owned allocation (pointee.subst σ)
    | .box pointee => .box (pointee.subst σ)
    | .unique κ pointee => .unique (κ.replace σ) (pointee.subst σ)
    | .shared κ pointee => .shared (κ.replace σ) (pointee.subst σ)
    | .product fields => .product (fields.subst σ)
    | .sum variants => .sum (variants.subst σ)
    | .function k args result declared =>
      let lifted : Substitution (lfts Γ k) (lfts Δ k) := σ.liftLfts k
      .function k (args.subst lifted) (result.subst lifted) (declared.replace (lifted.lift .lft))
    | .recursiveData body guard =>
      .recursiveData (body.mapLifetime (Atom.replace σ)) (RecursiveBody.mapLifetime_guarded _ guard)
    | .recursiveOpen body guard parameters =>
      .recursiveOpen (body.mapLifetime (Atom.replace σ)) (ParametricRecursiveBody.mapLifetime_guarded _ guard)
        (parameters.subst σ)

  def Types.subst {Γ Δ : List VarSort} {n : Nat} (σ : Substitution Γ Δ) (types : Types Γ n) : Types Δ n :=
    match types with
    | .nil => .nil
    | .cons ty rest => .cons (ty.subst σ) (rest.subst σ)
end

def Path.subst (σ : Substitution Γ Δ) : Path Γ → Path Δ
  | .root value => .root (value.replace σ)
  | .offset p k => .offset (p.subst σ) k

def Resource.subst (σ : Substitution Γ Δ) : Resource Γ → Resource Δ
  | .hasty p ty => .hasty (p.subst σ) (ty.subst σ)
  | .blocked p κ ty => .blocked (p.subst σ) (κ.replace σ) (ty.subst σ)

variable {GF : BundledGFunctors} [TypeG GF]

def Renaming.environment (ρ : Renaming Γ Δ) (env : Env GF Δ) : Env GF Γ :=
  ⟨fun i => env.lookup (ρ i)⟩

noncomputable def Term.interp (env : Env GF Γ) (s : VarSort) : Term Γ s → s.denote GF :=
  match s with
  | .val => Atom.interp env.lookup
  | .lft => Atom.interp env.lookup
  | .type => fun ty => Ty.interp ty env

noncomputable def Substitution.environment (σ : Substitution Γ Δ) (env : Env GF Δ) : Env GF Γ :=
  ⟨fun {s} i => Term.interp env s (σ i)⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
