module

public import Silmaril.Logic.Smt.NelsonOppen.Properties.Syntax.Defs
import Silmaril.Logic.Smt.NelsonOppen.Properties.Proofs.Syntax

@[expose] public section

namespace Silmaril.Logic.Smt.NelsonOppen.Properties

open Silmaril.Logic.Institution.Examples

variable {L : FOL.Signature} {n m : Nat} {Γ : Fin n → L.S} {Δ : Fin m → L.S}

/-- Extending and then restricting an assignment recovers the old variable values. -/
theorem restrict_appendAssignment {S : Type} {Γ : Fin n → S} {Θ : Fin m → S}
    {A : S → Type} (ρ : ∀ i, A (Γ i)) (τ : ∀ i, A (Θ i)) :
    restrict (oldVars Γ Θ) (appendAssignment ρ τ) = ρ :=
  Proofs.restrict_appendAssignment ρ τ

/-- A quantifier-free formula stays quantifier-free under variable renaming. -/
theorem renameFormula_quantifierFree (f : ContextMap Γ Δ) (φ : FOL.Formula L Γ)
    (h : QuantifierFree φ) : QuantifierFree (renameFormula f φ h) :=
  Proofs.renameFormula_quantifierFree f φ h

/-- The formula rendered from an arrangement has no quantifiers. -/
theorem arrangement_quantifierFree [DecidableEq L.S] (a : Arrangement Γ) :
    QuantifierFree (a.formula (Sg := L)) :=
  Proofs.arrangement_quantifierFree a

/-- Rename a query to a new context. -/
def Query.rename (φ : Query L Γ) (f : ContextMap Γ Δ) : Query L Δ :=
  ⟨renameFormula f φ.val φ.property, renameFormula_quantifierFree f φ.val φ.property⟩

/-- A renamed query is evaluated on the restricted assignment. -/
theorem Query.holds_rename (φ : Query L Γ) (f : ContextMap Γ Δ) (M : FOL.Structure L)
    (ρ : ∀ i, M.carrier (Δ i)) :
    (φ.rename f).val.Holds M ρ ↔ φ.val.Holds M (restrict f ρ) :=
  Proofs.holds_renameFormula f M ρ φ.val φ.property

/-- Every arrangement renders as a quantifier-free query in either language of the combination. -/
def Query.arrangement [DecidableEq L.S] (a : Arrangement Γ) : Query L Γ :=
  ⟨a.formula, arrangement_quantifierFree a⟩

/-- The rendered arrangement query tests the equality pattern of the assignment. -/
theorem Query.holds_arrangement [DecidableEq L.S] (a : Arrangement Γ) (M : FOL.Structure L)
    (ρ : ∀ i, M.carrier (Γ i)) :
    (Query.arrangement (L := L) a).val.Holds M ρ ↔ a.Realizes ρ :=
  Arrangement.holds_formula_iff a

/-- The conjunction holds exactly when every listed query holds. -/
theorem Query.holds_conjunction (qs : List (Query L Γ)) (M : FOL.Structure L)
    (ρ : ∀ i, M.carrier (Γ i)) :
    (Query.conjunction qs).val.Holds M ρ ↔ ∀ q ∈ qs, q.val.Holds M ρ :=
  Proofs.holds_conjunction qs M ρ

end Silmaril.Logic.Smt.NelsonOppen.Properties
