module

public import Silmaril.Logic.Smt.NelsonOppen.Arrangement

@[expose] public section

/-! # Quantifier-free syntax and fresh context variables -/

namespace Silmaril.Logic.Smt.NelsonOppen.Properties

open Silmaril.Logic.Institution.Examples

/-- Quantifier-free formulas use the institution's equality, relations, truth, negation and
conjunction. The restriction applies to local queries, while theory axioms may have quantifiers. -/
def QuantifierFree {L : FOL.Signature} : {n : Nat} → {Γ : Fin n → L.S} → FOL.Formula L Γ → Prop
  | _, _, .eq .. | _, _, .rel .. | _, _, .tt => True
  | _, _, .not φ => QuantifierFree φ
  | _, _, .and φ ψ => QuantifierFree φ ∧ QuantifierFree ψ
  | _, _, .all .. => False

/-- The quantifier-free conjunction supplied to a component theory. -/
abbrev Query (L : FOL.Signature) {n : Nat} (Γ : Fin n → L.S) :=
  {φ : FOL.Formula L Γ // QuantifierFree φ}

/-- Append fresh variables to the old context, with their sorts given by `Θ`. -/
def extend {S : Type} {n m : Nat} (Γ : Fin n → S) (Θ : Fin m → S) : Fin (n + m) → S :=
  Fin.addCases Γ Θ

/-- A sort-preserving variable map. -/
abbrev ContextMap {S : Type} {n m : Nat} (Γ : Fin n → S) (Δ : Fin m → S) :=
  ∀ i, Fiber Δ (Γ i)

/-- Include the old variables into an extended context. -/
def oldVars {S : Type} {n m : Nat} (Γ : Fin n → S) (Θ : Fin m → S) :
    ContextMap Γ (extend Γ Θ) :=
  fun i => ⟨i.castAdd m, Fin.addCases_left i⟩

/-- Include the fresh variables into an extended context. -/
def freshVars {S : Type} {n m : Nat} (Γ : Fin n → S) (Θ : Fin m → S) :
    ContextMap Θ (extend Γ Θ) :=
  fun i => ⟨i.natAdd n, Fin.addCases_right i⟩

/-- Combine assignments of the old and fresh variables. -/
def appendAssignment {S : Type} {n m : Nat} {Γ : Fin n → S} {Θ : Fin m → S} {A : S → Type}
    (ρ : ∀ i, A (Γ i)) (τ : ∀ i, A (Θ i)) : ∀ i, A (extend Γ Θ i) :=
  Fin.addCases (motive := fun i => A (extend Γ Θ i))
    (fun i => (oldVars Γ Θ i).property.symm ▸ ρ i)
    (fun i => (freshVars Γ Θ i).property.symm ▸ τ i)

/-- Restrict an assignment along a sort-preserving variable map. -/
def restrict {S : Type} {n m : Nat} {Γ : Fin n → S} {Δ : Fin m → S} {A : S → Type}
    (f : ContextMap Γ Δ) (ρ : ∀ i, A (Δ i)) : ∀ i, A (Γ i) :=
  fun i => fiberValue ρ (f i)

/-- Rename variables in a term along a sort-preserving context map. -/
def renameTerm {L : FOL.Signature} {n m : Nat} {Γ : Fin n → L.S} {Δ : Fin m → L.S}
    (f : ContextMap Γ Δ) : {s : L.S} → EQ.Term L.toSignature Γ s → EQ.Term L.toSignature Δ s
  | _, .var i => Arrangement.fiberTerm (f i)
  | _, .app o args => .app o fun j => renameTerm f (args j)

/-- Rename a quantifier-free formula along a sort-preserving context map. -/
def renameFormula {L : FOL.Signature} {n m : Nat} {Γ : Fin n → L.S} {Δ : Fin m → L.S}
    (f : ContextMap Γ Δ) : (φ : FOL.Formula L Γ) → QuantifierFree φ → FOL.Formula L Δ
  | .eq t u, _ => .eq (renameTerm f t) (renameTerm f u)
  | .rel r args, _ => .rel r fun j => renameTerm f (args j)
  | .tt, _ => .tt
  | .not φ, h => .not (renameFormula f φ h)
  | .and φ ψ, h => .and (renameFormula f φ h.1) (renameFormula f ψ h.2)
  | .all .., h => False.elim h

namespace Query

variable {L : FOL.Signature} {n : Nat} {Γ : Fin n → L.S}

/-- Conjoin two quantifier-free queries. -/
def and (φ ψ : Query L Γ) : Query L Γ :=
  ⟨.and φ.val ψ.val, φ.property, ψ.property⟩

/-- Conjoin a list of quantifier-free formulas. -/
def conjunction (qs : List (Query L Γ)) : Query L Γ :=
  qs.foldr and ⟨.tt, trivial⟩

end Query

end Silmaril.Logic.Smt.NelsonOppen.Properties
