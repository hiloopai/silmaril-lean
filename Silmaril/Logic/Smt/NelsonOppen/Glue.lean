module

public import Silmaril.Logic.Smt.NelsonOppen.Glue.Defs
import Silmaril.Proofs.Logic.Smt.NelsonOppen.Glue

@[expose] public section

/-! # Satisfaction in transported and glued first-order structures -/

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

/-- Term evaluation commutes with transport of the structure and the assignment. -/
theorem eval_transport {Sg : FOL.Signature} (M : FOL.Structure Sg) {C : Sg.S → Type}
    (e : ∀ s, M.carrier s ≃ C s) {k : Nat} {Γ : Fin k → Sg.S}
    (ρ : ∀ i, M.carrier (Γ i)) {s : Sg.S} (t : EQ.Term Sg.toSignature Γ s) :
    t.eval (transport M e).toAlgebra (fun i => e (Γ i) (ρ i)) =
      e s (t.eval M.toAlgebra ρ) :=
  Proofs.Logic.Smt.NelsonOppen.eval_transport M e ρ t

/-- Transport preserves and reflects satisfaction under the transported assignment, including
formulas with quantifiers. -/
theorem formula_holds_transport {Sg : FOL.Signature} (M : FOL.Structure Sg) {C : Sg.S → Type}
    (e : ∀ s, M.carrier s ≃ C s) {k : Nat} {Γ : Fin k → Sg.S}
    (φ : FOL.Formula Sg Γ) (ρ : ∀ i, M.carrier (Γ i)) :
    φ.Holds (transport M e) (fun i => e (Γ i) (ρ i)) ↔ φ.Holds M ρ :=
  Proofs.Logic.Smt.NelsonOppen.formula_holds_transport M e φ ρ

/-- Transport preserves and reflects truth of first-order sentences. -/
theorem sentence_holds_transport {Sg : FOL.Signature} (M : FOL.Structure Sg) {C : Sg.S → Type}
    (e : ∀ s, M.carrier s ≃ C s) (φ : FOL.Sentence Sg) :
    φ.Holds (transport M e) ↔ φ.Holds M :=
  Proofs.Logic.Smt.NelsonOppen.sentence_holds_transport M e φ

/-- Transport preserves and reflects satisfaction of any set of first-order sentences. -/
theorem models_transport_iff {Sg : FOL.Signature} (M : FOL.Structure Sg) {C : Sg.S → Type}
    (e : ∀ s, M.carrier s ≃ C s) (T : Set (FOL.Sentence Sg)) :
    transport M e ∈ (FOL.room Sg).modelsOf T ↔ M ∈ (FOL.room Sg).modelsOf T :=
  Proofs.Logic.Smt.NelsonOppen.models_transport_iff M e T

/-- Given equivalent carriers at each sort, two finite assignments with the same equality
pattern within each sort admit a family of equivalences aligning their values pointwise. -/
theorem exists_equiv_align {S : Type} {A B : S → Type} (e : ∀ s, A s ≃ B s)
    {k : Nat} {Γ : Fin k → S} (ρ : ∀ i, A (Γ i)) (τ : ∀ i, B (Γ i))
    (pattern : ∀ i j, Γ i = Γ j → (HEq (ρ i) (ρ j) ↔ HEq (τ i) (τ j))) :
    ∃ f : ∀ s, A s ≃ B s, ∀ i, f (Γ i) (ρ i) = τ i :=
  Proofs.Logic.Smt.NelsonOppen.exists_equiv_align e ρ τ pattern

section Glue

variable {S : Type} {L R : Language S} (M : FOL.Structure L.toFOL)
    (N : FOL.Structure R.toFOL) (e : ∀ s, N.carrier s ≃ M.carrier s)

/-- The left reduct of the glued model is the original left model. -/
theorem reduct_glue_inl : (FOL.Structure.reduct (L.inl R)).obj (glue M N e) = M :=
  rfl

/-- The right reduct of the glued model is the right model transported to the common carriers. -/
theorem reduct_glue_inr :
    (FOL.Structure.reduct (L.inr R)).obj (glue M N e) = transport N e :=
  rfl

/-- Left formulas retain their truth under the same assignment in the glued model. -/
theorem formula_holds_glue_inl {k : Nat} {Γ : Fin k → S}
    (φ : FOL.Formula L.toFOL Γ) (ρ : ∀ i, M.carrier (Γ i)) :
    (φ.map (L.inl R)).Holds (glue M N e) ρ ↔ φ.Holds M ρ :=
  FOL.Formula.holds_map (L.inl R) (glue M N e) φ ρ

/-- Right formulas retain their truth under the transported assignment in the glued model. -/
theorem formula_holds_glue_inr {k : Nat} {Γ : Fin k → S}
    (φ : FOL.Formula R.toFOL Γ) (ρ : ∀ i, N.carrier (Γ i)) :
    (φ.map (L.inr R)).Holds (glue M N e) (fun i => e (Γ i) (ρ i)) ↔ φ.Holds N ρ :=
  (FOL.Formula.holds_map (L.inr R) (glue M N e) φ _).trans (formula_holds_transport N e φ ρ)

/-- Left sentences retain their truth in the glued model. -/
theorem sentence_holds_glue_inl (φ : FOL.Sentence L.toFOL) :
    (φ.map (L.inl R)).Holds (glue M N e) ↔ φ.Holds M :=
  FOL.Sentence.holds_map (L.inl R) (glue M N e) φ

/-- Right sentences retain their truth in the glued model. -/
theorem sentence_holds_glue_inr (φ : FOL.Sentence R.toFOL) :
    (φ.map (L.inr R)).Holds (glue M N e) ↔ φ.Holds N :=
  (FOL.Sentence.holds_map (L.inr R) (glue M N e) φ).trans (sentence_holds_transport N e φ)

/-- The glued model satisfies the union of the translated theories iff each original model
satisfies its own theory. The theory sets may contain arbitrary first-order sentences. -/
theorem models_glue_iff (T : Set (FOL.Sentence L.toFOL)) (U : Set (FOL.Sentence R.toFOL)) :
    glue M N e ∈ (FOL.room (L.sum R).toFOL).modelsOf
      (FOL.Sentence.map (L.inl R) '' T ∪ FOL.Sentence.map (L.inr R) '' U) ↔
    M ∈ (FOL.room L.toFOL).modelsOf T ∧ N ∈ (FOL.room R.toFOL).modelsOf U :=
  Proofs.Logic.Smt.NelsonOppen.models_glue_iff M N e T U

end Glue

end Silmaril.Logic.Smt.NelsonOppen
