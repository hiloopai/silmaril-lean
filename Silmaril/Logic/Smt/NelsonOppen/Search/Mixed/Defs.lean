module

public import Silmaril.Logic.Institution.Solving.Defs
public import Silmaril.Logic.Smt.NelsonOppen.Purification.Composition.Thms
public import Silmaril.Logic.Smt.NelsonOppen.Search.Refutation.Thms

@[expose] public section

/-! # Satisfiability of mixed signed atoms -/

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k : Nat} {Γ : Fin k → S}

/-- The union of the background theories translated through the tagged inclusions. -/
def taggedTheory (T : Set (FOL.Sentence L.toFOL)) (U : Set (FOL.Sentence R.toFOL)) :
    Set (FOL.Sentence (L.sum R).toFOL) :=
  FOL.Sentence.map (L.inl R) '' T ∪ FOL.Sentence.map (L.inr R) '' U

/-- A finite conjunction of mixed signed atoms under an assignment to the original scope. -/
def MixedSat (T : Set (FOL.Sentence L.toFOL)) (U : Set (FOL.Sentence R.toFOL))
    (input : List (Literal (L.sum R) Γ)) : Prop :=
  SideSat (taggedTheory T U) Γ (input.map Literal.toFormula)

/-- Bind the variables of a formula in context order using the FOL existential encoding. -/
def existentialClosure {Sg : FOL.Signature} :
    {n : Nat} → {Δ : Fin n → Sg.S} → FOL.Formula Sg Δ → FOL.Sentence Sg
  | 0, Δ, φ => ⟨Δ, φ⟩
  | _ + 1, _, φ => existentialClosure (.not (.all rfl (.not φ)))

/-- Encode the original conjunction as one FOL sentence beside the tagged background theory. -/
def mixedSentences (T : Set (FOL.Sentence L.toFOL)) (U : Set (FOL.Sentence R.toFOL))
    (input : List (Literal (L.sum R) Γ)) : Set (FOL.Sentence (L.sum R).toFOL) :=
  taggedTheory T U ∪ {existentialClosure ((input.map Literal.toFormula).foldr .and .tt)}

/-- A pure problem with its finite sorted context, which may change during purification. -/
structure ScopedPureProblem (L R : Language S) where
  size : Nat
  scope : Fin size → S
  problem : PureProblem L R scope

/-- Produce the two pure lists and keep their common enlarged scope. -/
def purifyProblem (input : List (Literal (L.sum R) Γ)) : ScopedPureProblem L R :=
  let out := purify input
  ⟨out.size, out.scope, (out.left, out.right)⟩

end Silmaril.Logic.Smt.NelsonOppen
