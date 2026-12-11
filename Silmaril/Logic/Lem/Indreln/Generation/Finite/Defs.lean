module

public import Silmaril.Logic.Lem.Indreln.Generation.Predicate.Defs
public import Silmaril.Semantics.SOS.Defs

/-! # Predicate execution by finite instantiation of conjunctive rules -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Finite

open Core Silmaril.Semantics

/-- Firing a rule discharges every alternative with the same conclusion.
An unsupported cycle cannot add its first fact. -/
def saturate {α : Type} [DecidableEq α] : Nat → List (SOS.Rule α) → List α → List α
  | 0, _, done => done
  | fuel+1, todo, done =>
    match todo.find? (fun r => decide (∀ x ∈ r.premises, x ∈ done)) with
    | none => done
    | some r => saturate fuel (todo.filter fun p => p.conclusion != r.conclusion) (r.conclusion :: done)

variable {F : Fragment} {n m : Nat} {σ : Signature n m} {T : TypeModel} {δ : TyEnv n}
  {B : Block F σ}

/-- It is the rule locals that must be enumerable. Relation arguments
need only have decidable equality, even if their types are infinite. -/
structure Assignments (T : TypeModel) (δ : TyEnv n) (B : Block F σ) where
  rows : (k : Slot B) → List (@Env n _ T δ (clause B k).locals.types)
  full : ∀ k ρ, ρ ∈ rows k

def Small (B : Block F σ) : Prop :=
  ∀ k : Slot B, (clause B k).locals.arity ≤ 8 ∧ ∀ j, (clause B k).locals.types j = .bool

instance : Decidable (Small B) := by unfold Small Slot; infer_instance

variable (M : Model F) (a : Assignments T δ B)

def groundRule (r : Rule F σ) (ρ : Env δ r.locals.types) : SOS.Rule (Fact T σ δ) :=
  ⟨List.ofFn fun j => (child r j).fact M δ ρ, r.head.fact M δ ρ⟩

def presentation : List (SOS.Rule (Fact T σ δ)) :=
  (List.finRange B.rules.length).flatMap fun k =>
    let r := clause B k
    ((a.rows k).filter fun ρ => guards M δ ρ r.premise).map (groundRule M r)

def table (eqs : EqualArgs T σ δ) : List (Fact T σ δ) :=
  letI (i : Fin m) := eqs i
  let rs := presentation M a
  saturate rs.length rs []

def model (assign : ∀ δ, Assignments T δ B) (eqs : ∀ δ, EqualArgs T σ δ) : Model (declarations σ)
  | _, .rel i, δ =>
    letI (j : Fin m) := eqs δ j
    let xs := table M (assign δ) (eqs δ)
    Curried.curry δ (σ i).types .bool fun args => decide ((⟨i, args⟩ : Fact T σ δ) ∈ xs)

end Silmaril.Logic.Lem.Indreln.Generation.Finite
