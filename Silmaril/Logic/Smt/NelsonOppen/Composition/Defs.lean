module

public import Silmaril.Logic.Smt.NelsonOppen.Glue.Defs

@[expose] public section

/-! # Satisfiability over fixed sorts and disjoint signatures -/

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k : Nat}

/-- A model of the background theory with an assignment satisfying the whole formula list. -/
def Satisfies (T : Set (FOL.Sentence L.toFOL)) {Γ : Fin k → S}
    (Φ : List (FOL.Formula L.toFOL Γ)) (M : FOL.Structure L.toFOL)
    (ρ : ∀ i, M.carrier (Γ i)) : Prop :=
  M ∈ (FOL.room L.toFOL).modelsOf T ∧ ∀ φ ∈ Φ, φ.Holds M ρ

/-- Satisfiability in a component language over the finite sorted context `Γ`. -/
def SideSat (T : Set (FOL.Sentence L.toFOL)) (Γ : Fin k → S)
    (Φ : List (FOL.Formula L.toFOL Γ)) : Prop :=
  ∃ (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Γ i)), Satisfies T Φ M ρ

/-- Satisfiability with the carrier of every sort equivalent to the prescribed carrier. -/
def SatOn (C : S → Type) (T : Set (FOL.Sentence L.toFOL)) (Γ : Fin k → S)
    (Φ : List (FOL.Formula L.toFOL Γ)) : Prop :=
  ∃ (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Γ i)),
    Satisfies T Φ M ρ ∧ Nonempty (∀ s, M.carrier s ≃ C s)

/-- Every satisfiable finite formula list over `T` has a model of the specified sortwise
cardinalities. This applies also after adjoining equality and disequality constraints. -/
def CardinalAvailable (C : S → Type) (T : Set (FOL.Sentence L.toFOL)) : Prop :=
  ∀ ⦃k : Nat⦄ (Γ : Fin k → S) (Φ : List (FOL.Formula L.toFOL Γ)),
    SideSat T Γ Φ → SatOn C T Γ Φ

/-- A single model of the two tagged theories with one common assignment satisfying both
translated lists. The theories can be arbitrary sets of first-order sentences. -/
def CombinedSat (T : Set (FOL.Sentence L.toFOL)) (U : Set (FOL.Sentence R.toFOL))
    (Γ : Fin k → S) (Φ : List (FOL.Formula L.toFOL Γ)) (Ψ : List (FOL.Formula R.toFOL Γ)) :
    Prop :=
  SideSat (L := L.sum R) (FOL.Sentence.map (L.inl R) '' T ∪ FOL.Sentence.map (L.inr R) '' U) Γ
    (List.append (α := FOL.Formula (L.sum R).toFOL Γ)
      (Φ.map (FOL.Formula.map (L.inl R))) (Ψ.map (FOL.Formula.map (L.inr R))))

/-- Component witnesses with equivalent carriers at every sort and matching equality among
same-sort context variables. -/
def EquicardinalSat (T : Set (FOL.Sentence L.toFOL)) (U : Set (FOL.Sentence R.toFOL))
    (Γ : Fin k → S) (Φ : List (FOL.Formula L.toFOL Γ)) (Ψ : List (FOL.Formula R.toFOL Γ)) :
    Prop :=
  ∃ (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Γ i))
    (N : FOL.Structure R.toFOL) (τ : ∀ i, N.carrier (Γ i)),
    Satisfies T Φ M ρ ∧ Satisfies U Ψ N τ ∧ Nonempty (∀ s, N.carrier s ≃ M.carrier s) ∧
      ∀ i j, Γ i = Γ j → (HEq (ρ i) (ρ j) ↔ HEq (τ i) (τ j))

end Silmaril.Logic.Smt.NelsonOppen
