module

public import Silmaril.Logic.Smt.NelsonOppen.Search.Mixed.Defs

public section

namespace Silmaril.Logic.Smt.NelsonOppen.MixedProofs

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k : Nat} {Γ : Fin k → S}
  {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}

private theorem conjunction_holds {Sg : FOL.Signature} {Δ : Fin k → Sg.S}
    (M : FOL.Structure Sg) (ρ : ∀ i, M.carrier (Δ i)) (Φ : List (FOL.Formula Sg Δ)) :
    (Φ.foldr FOL.Formula.and FOL.Formula.tt).Holds M ρ ↔ ∀ φ ∈ Φ, φ.Holds M ρ := by
  induction Φ with
  | nil => simp [FOL.Formula.Holds]
  | cons φ Φ ih =>
    change (φ.Holds M ρ ∧ (Φ.foldr FOL.Formula.and FOL.Formula.tt).Holds M ρ) ↔ _
    simp only [ih, List.forall_mem_cons]

theorem holds_existentialClosure {Sg : FOL.Signature} {Δ : Fin k → Sg.S}
    (M : FOL.Structure Sg) (φ : FOL.Formula Sg Δ) :
    (existentialClosure φ).Holds M ↔ ∃ ρ, φ.Holds M ρ := by
  classical
  induction k with
  | zero =>
    change φ.Holds M (fun i => i.elim0) ↔ _
    refine ⟨fun h => ⟨fun i => i.elim0, h⟩, ?_⟩
    rintro ⟨ρ, h⟩
    exact (show ρ = (fun i => i.elim0) from funext fun i => i.elim0) ▸ h
  | succ k ih =>
    rw [existentialClosure, ih]
    change (∃ ρ : (i : Fin k) → M.carrier (Δ i.succ),
      ¬ ∀ τ : (j : Fin (k + 1)) → M.carrier (Δ j),
        (∀ i : Fin k, HEq (τ i.succ) (ρ i)) → ¬ φ.Holds M τ) ↔ _
    constructor
    · rintro ⟨ρ, h⟩
      by_contra hn
      exact h fun τ _ hτ => hn ⟨τ, hτ⟩
    · rintro ⟨τ, hτ⟩
      exact ⟨fun i => τ i.succ, fun h => h τ (fun _ => HEq.rfl) hτ⟩

theorem satisfiable_mixedSentences_iff (input : List (Literal (L.sum R) Γ)) :
    (FOL.room (L.sum R).toFOL).Satisfiable (mixedSentences T U input) ↔ MixedSat T U input := by
  constructor
  · rintro ⟨M, h⟩
    have hex := holds_existentialClosure M ((input.map Literal.toFormula).foldr .and .tt)
    obtain ⟨ρ, hρ⟩ := hex.1 (h _ (Or.inr rfl))
    exact ⟨M, ρ, fun φ hφ => h φ (Or.inl hφ), (conjunction_holds M ρ _).1 hρ⟩
  · rintro ⟨M, ρ, hT, hΦ⟩
    refine ⟨M, fun φ hφ => ?_⟩
    rcases hφ with hφ | hφ
    · exact hT φ hφ
    · change φ = _ at hφ
      subst φ
      exact (holds_existentialClosure M _).2 ⟨ρ, (conjunction_holds M ρ _).2 hΦ⟩

end Silmaril.Logic.Smt.NelsonOppen.MixedProofs
