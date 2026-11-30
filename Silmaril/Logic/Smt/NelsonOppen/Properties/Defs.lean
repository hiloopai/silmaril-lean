module

public import Silmaril.Logic.Smt.NelsonOppen.Properties.Syntax.Thms
public import Silmaril.Logic.Smt.NelsonOppen.Composition.Thms

@[expose] public section

/-! # Theory properties over common sorts

Every sort is common to both languages. The contexts explicitly list the variables under
consideration, including fresh ones. The underlying FOL institution permits empty sorts.
The standard nonempty-sort semantics is obtained with theories that require nonempty
carriers. The single-sorted shiny property below explicitly requires this convention.

Smoothness, stable finiteness and the witness conditions constrain quantifier-free queries.
The ambient theory can contain arbitrary first-order sentences.

The common-sort and explicit-context conventions specialize the definitions in the
literature. For polite theory properties, see [Combining Combination Properties, Part I]
(https://doi.org/10.1007/s10817-025-09746-5). For shininess, see [Combining Nonstably
Infinite Theories](https://doi.org/10.1007/s10817-005-5204-9).
-/

namespace Silmaril.Logic.Smt.NelsonOppen.Properties

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L : Language S}

/-- Sort equality is unchanged by viewing a fixed-sort language as a FOL signature. -/
scoped instance (L : Language S) [DecidableEq S] : DecidableEq L.toFOL.S :=
  inferInstanceAs (DecidableEq S)

/-- Theory satisfaction in the existing first-order institution. -/
abbrev Models (T : Set (FOL.Sentence L.toFOL)) (M : FOL.Structure L.toFOL) : Prop :=
  M ∈ (FOL.room L.toFOL).modelsOf T

/-- Smoothness permits every sortwise increase in cardinality. The new model satisfies the same
theory and query, with an assignment that may differ from the original assignment. -/
def Smooth (T : Set (FOL.Sentence L.toFOL)) : Prop :=
  ∀ {n : Nat} {Γ : Fin n → S} (q : Query L.toFOL Γ)
    (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Γ i)),
    Models T M → q.val.Holds M ρ →
    ∀ (C : S → Type), (∀ s, Nonempty (M.carrier s ↪ C s)) →
    ∃ (N : FOL.Structure L.toFOL) (σ : ∀ i, N.carrier (Γ i)),
      Models T N ∧ q.val.Holds N σ ∧ Nonempty (∀ s, N.carrier s ≃ C s)

/-- Every element of each common sort is the value of a variable of that sort. -/
def Covers {n : Nat} {Γ : Fin n → S} {A : S → Type} (ρ : ∀ i, A (Γ i)) : Prop :=
  ∀ s, Function.Surjective (fiberValue ρ (s := s))

/-- A satisfying model whose carriers are exactly the images of the explicitly listed
variables. Each carrier is finite since the context is finite. -/
def FinitelyWitnessed (T : Set (FOL.Sentence L.toFOL)) {n : Nat} {Γ : Fin n → S}
    (q : Query L.toFOL Γ) : Prop :=
  ∃ (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Γ i)),
    Models T M ∧ q.val.Holds M ρ ∧ Covers ρ

/-- The output of a syntactic witness transformation. The old variables come first, followed
by the fresh variables, and the resulting query has no quantifiers. -/
structure Witness (L : Language S) {n : Nat} (Γ : Fin n → S) where
  extra : Nat
  sorts : Fin extra → S
  query : Query L.toFOL (extend Γ sorts)

/-- A uniform syntactic witness transformation, as data. An executable instance supplies a
computable Lean definition of this function. -/
abbrev WitnessTransform (L : Language S) :=
  ∀ {n : Nat} {Γ : Fin n → S}, Query L.toFOL Γ → Witness L Γ

/-- In each model of the theory, the input holds exactly when its assignment can be extended
on that very model to satisfy the witness query. -/
def Witness.Equivalent (T : Set (FOL.Sentence L.toFOL)) {n : Nat} {Γ : Fin n → S}
    (q : Query L.toFOL Γ) (w : Witness L Γ) : Prop :=
  ∀ (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Γ i)), Models T M →
    (q.val.Holds M ρ ↔ ∃ σ : ∀ i, M.carrier (extend Γ w.sorts i),
      restrict (oldVars Γ w.sorts) σ = ρ ∧ w.query.val.Holds M σ)

/-- Ordinary finite witnessability requires an equivalent witness whose satisfiability
implies finite witnessing. -/
structure FinitelyWitnessable (T : Set (FOL.Sentence L.toFOL)) (w : WitnessTransform L) : Prop where
  equivalent : ∀ {n : Nat} {Γ : Fin n → S} (q : Query L.toFOL Γ), (w q).Equivalent T q
  witnessed : ∀ {n : Nat} {Γ : Fin n → S} (q : Query L.toFOL Γ),
    SideSat T (extend Γ (w q).sorts) [(w q).query.val] → FinitelyWitnessed T (w q).query

/-- Strong finite witnessability applies to the *same* witness after an arbitrary arrangement.
The sort-preserving injection into `Δ` allows the arrangement to introduce more variables
and to list the witness variables in any order. -/
structure StronglyFinitelyWitnessable [DecidableEq S]
    (T : Set (FOL.Sentence L.toFOL)) (w : WitnessTransform L) : Prop where
  equivalent : ∀ {n : Nat} {Γ : Fin n → S} (q : Query L.toFOL Γ), (w q).Equivalent T q
  witnessed : ∀ {n m : Nat} {Γ : Fin n → S} {Δ : Fin m → S} (q : Query L.toFOL Γ)
    (f : ContextMap (extend Γ (w q).sorts) Δ) (_hf : Function.Injective fun i => (f i).val)
    (a : Arrangement Δ),
    SideSat T Δ [((w q).query.rename f).val, (Query.arrangement (L := L.toFOL) a).val] →
    FinitelyWitnessed T (((w q).query.rename f).and (Query.arrangement a))

/-- Ordinary politeness pairs smoothness with ordinary finite witnessability. -/
structure Polite (T : Set (FOL.Sentence L.toFOL)) (w : WitnessTransform L) : Prop where
  smooth : Smooth T
  witnesses : FinitelyWitnessable T w

/-- The strong form of politeness used for generalized combination. -/
structure StronglyPolite [DecidableEq S] (T : Set (FOL.Sentence L.toFOL))
    (w : WitnessTransform L) : Prop where
  smooth : Smooth T
  witnesses : StronglyFinitelyWitnessable T w

section SingleSort

variable {L : Language Unit}

/-- Stable finiteness for the single-sorted language: every satisfiable quantifier-free
query has a finite model of the theory. -/
def StablyFinite (T : Set (FOL.Sentence L.toFOL)) : Prop :=
  ∀ {n : Nat} {Γ : Fin n → Unit} (q : Query L.toFOL Γ),
    SideSat T Γ [q.val] →
    ∃ (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Γ i)),
      Models T M ∧ q.val.Holds M ρ ∧ Finite (M.carrier ())

/-- A semantic minimum cardinal is attained by a finite model, and `Fin size` embeds in
the carrier of every realizing model, including infinite models. -/
structure IsMinimum (T : Set (FOL.Sentence L.toFOL)) {n : Nat} {Γ : Fin n → Unit}
    (q : Query L.toFOL Γ) (size : Nat) : Prop where
  attained : ∃ (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Γ i)),
    Models T M ∧ q.val.Holds M ρ ∧ Nonempty (M.carrier () ≃ Fin size)
  lowerBound : ∀ (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Γ i)),
    Models T M → q.val.Holds M ρ → Nonempty (Fin size ↪ M.carrier ())

/-- A minimum-cardinality procedure. Its result has meaning on satisfiable inputs, where it
must be the actual minimum. An executable instance supplies a computable Lean function.
In particular its value alone gives no satisfiability decision on arbitrary inputs. -/
structure MinimumProcedure (T : Set (FOL.Sentence L.toFOL)) where
  size : ∀ {n : Nat} {Γ : Fin n → Unit}, Query L.toFOL Γ → Nat
  correct : ∀ {n : Nat} {Γ : Fin n → Unit} (q : Query L.toFOL Γ),
    SideSat T Γ [q.val] → IsMinimum T q (size q)

/-- Classic single-sorted shiny conditions, with nonempty models and an explicit procedure
for the minimum finite cardinal on satisfiable quantifier-free conjunctions. -/
structure Shiny (T : Set (FOL.Sentence L.toFOL)) where
  nonempty : ∀ M, Models T M → Nonempty (M.carrier ())
  smooth : Smooth T
  stablyFinite : StablyFinite T
  minimum : MinimumProcedure T

/-- A single-sorted local formula list has a model with at least the requested cardinal. -/
def SideSatAtLeast (size : Nat) (T : Set (FOL.Sentence L.toFOL)) {n : Nat} (Γ : Fin n → Unit)
    (Φ : List (FOL.Formula L.toFOL Γ)) : Prop :=
  ∃ (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Γ i)),
    Satisfies T Φ M ρ ∧ Nonempty (Fin size ↪ M.carrier ())

end SingleSort

end Silmaril.Logic.Smt.NelsonOppen.Properties
