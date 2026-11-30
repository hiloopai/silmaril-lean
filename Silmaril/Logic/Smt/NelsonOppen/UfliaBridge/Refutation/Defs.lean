module

public import Silmaril.Logic.Smt.NelsonOppen.Search.Mixed.Defs
public import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Defs

@[expose] public section

/-! # Mixed refutation input for typed UFLIA -/

namespace Silmaril.Logic.Smt.NelsonOppen.UfliaBridge

open Silmaril.Logic.Institution.Examples

variable {U : Type} {A : Uflia.Signature U}

/-- The signed ground equality becomes an equality literal for the generic purifier. -/
def SignedEquality.toLiteral {S : Type} {L : Language S} (e : SignedEquality L) :
    Literal L Fin.elim0 :=
  ⟨e.positive, .eq e.lhs e.rhs⟩

/-- Translate the assertions of a typed ground problem in their original order. -/
def mixedInput (Γ : Uflia.Problem A) : List (Literal (language A) Fin.elim0) :=
  Γ.map fun φ => (translateAssertion φ).toLiteral

/-- Every sentence of the right background theory must hold with standard UFLIA built-ins. -/
def ValidBuiltinTheory (T : Set (FOL.Sentence (builtinLanguage U).toFOL)) : Prop :=
  ∀ C : Uflia.Carriers U, builtinStructure C ∈ (FOL.room (builtinLanguage U).toFOL).modelsOf T

/-- The local evidence is indexed by the two arranged formula lists generated from the
typed problem. Each arrangement needs evidence for at least one side. -/
abbrev Evidence [DecidableEq U]
    (EL : {n : Nat} → (Δ : Fin n → Uflia.SortCode U) →
      List (FOL.Formula (ufLanguage A).toFOL Δ) → Type)
    (ER : {n : Nat} → (Δ : Fin n → Uflia.SortCode U) →
      List (FOL.Formula (builtinLanguage U).toFOL Δ) → Type)
    (Γ : Uflia.Problem A) :=
  RefutationEvidence (EL (purify (mixedInput Γ)).scope) (ER (purify (mixedInput Γ)).scope)
    (purifyProblem (mixedInput Γ)).problem

end Silmaril.Logic.Smt.NelsonOppen.UfliaBridge
