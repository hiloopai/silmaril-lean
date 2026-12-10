module

public import Silmaril.Logic.Lem.Core.Defs
public import Silmaril.Semantics.Accept.Rel.Defs

/-! # Linked positive Lem inductive relations

A block shares a telescope of type parameters. A relation's arguments and
a rule's universally bound locals each have an ordered telescope of monotypes.
The types of calls and conclusions enforce saturation, scope and uniform
type instantiation. Ordinary terms can refer only to the earlier fragment.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln

open Core

structure Telescope (n : Nat) where
  arity : Nat
  types : Ctx n arity

abbrev Signature (n m : Nat) := Fin m → Telescope n

variable {n m d : Nat} {F : Fragment} {σ : Signature n m} {Γ : Ctx n d}

/-- A fully applied member of the block. -/
structure Atom (F : Fragment) (σ : Signature n m) (Γ : Ctx n d) where
  rel : Fin m
  args : ∀ j, Term F Γ ((σ rel).types j)

/-- A finite positive expression. A test can use arbitrary earlier predicates. -/
inductive Premise (F : Fragment) (σ : Signature n m) (Γ : Ctx n d) where
  | test (t : Term F Γ .bool)
  | call (a : Atom F σ Γ)
  | both (p q : Premise F σ Γ)
  | either (p q : Premise F σ Γ)

structure Rule (F : Fragment) (σ : Signature n m) where
  name : String
  locals : Telescope n
  premise : Premise F σ locals.types
  head : Atom F σ locals.types

/-- Additional declaration checks after scope, types and positivity have
been enforced by the intrinsic constructors. -/
def WellFormed (names : Fin m → String) (rules : List (Rule F σ)) : Prop :=
  0 < m ∧ (List.ofFn names).Nodup ∧ (rules.map Rule.name).Nodup ∧
    ∀ i, i ∈ rules.map (fun r => r.head.rel)

instance (names : Fin m → String) (rules : List (Rule F σ)) :
    Decidable (WellFormed names rules) := by unfold WellFormed; infer_instance

structure Block (F : Fragment) (σ : Signature n m) where
  names : Fin m → String
  rules : List (Rule F σ)
  wf : WellFormed names rules

variable (T : TypeModel)

abbrev Args (σ : Signature n m) (δ : TyEnv n) (i : Fin m) := Env δ (σ i).types
abbrev Fact (σ : Signature n m) (δ : TyEnv n) := Σ i, Args T σ δ i
abbrev Relations (σ : Signature n m) (δ : TyEnv n) := Accept.IndexedLang (Args T σ δ)

variable {T} (M : Model F) (δ : TyEnv n)

def Atom.fact (a : Atom F σ Γ) (ρ : Env δ Γ) : Fact T σ δ :=
  ⟨a.rel, fun j => (a.args j).eval M δ ρ⟩

def Fact.holds {δ : TyEnv n} (a : Fact T σ δ) (X : Relations T σ δ) : Prop := a.2 ∈ X a.1

def Premise.holds (X : Relations T σ δ) (ρ : Env δ Γ) : Premise F σ Γ → Prop
  | .test t => t.eval M δ ρ = true
  | .call a => (a.fact M δ ρ).holds X
  | .both p q => p.holds X ρ ∧ q.holds X ρ
  | .either p q => p.holds X ρ ∨ q.holds X ρ

/-- Shallow rule interpretation. Each assignment gives one implication. -/
def Rule.closed (r : Rule F σ) (X : Relations T σ δ) : Prop :=
  ∀ ρ, r.premise.holds M δ X ρ → (r.head.fact M δ ρ).holds X

def consequences (rs : Set (Rule F σ)) (X : Relations T σ δ) : Relations T σ δ :=
  fun i => {xs | ∃ r ∈ rs, ∃ ρ, r.premise.holds M δ X ρ ∧ r.head.fact M δ ρ = ⟨i, xs⟩}

end Silmaril.Logic.Lem.Indreln
