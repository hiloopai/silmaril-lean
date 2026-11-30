module

public import Silmaril.Logic.Smt.NelsonOppen.Search.Defs
import Silmaril.Logic.Smt.NelsonOppen.Composition.Thms

public section

namespace Silmaril.Logic.Smt.NelsonOppen.SearchProofs

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k : Nat} {Γ : Fin k → S}
  {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}
  {Φ : List (FOL.Formula L.toFOL Γ)} {Ψ : List (FOL.Formula R.toFOL Γ)}

theorem satisfies_augment_iff [DecidableEq S] (a : Arrangement Γ)
    {M : FOL.Structure L.toFOL} {ρ : ∀ i, M.carrier (Γ i)} :
    Satisfies T (a.augment Φ) M ρ ↔ Satisfies T Φ M ρ ∧ a.Realizes ρ := by
  let _ : DecidableEq L.toFOL.S := ‹DecidableEq S›
  constructor
  · rintro ⟨hT, h⟩
    exact ⟨⟨hT, fun φ hφ => h φ (List.mem_cons_of_mem _ hφ)⟩,
      (Arrangement.holds_formula_iff (Sg := L.toFOL) a).1 (h _ List.mem_cons_self)⟩
  · rintro ⟨⟨hT, hΦ⟩, ha⟩
    refine ⟨hT, fun φ hφ => ?_⟩
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact (Arrangement.holds_formula_iff (Sg := L.toFOL) a).2 ha
    · exact hΦ φ hφ

private theorem cast_eq_iff_heq {A : S → Type} {s t u : S}
    (hs : s = u) (ht : t = u) (x : A s) (y : A t) :
    (hs ▸ x : A u) = (ht ▸ y : A u) ↔ HEq x y := by
  subst s
  subst t
  exact ⟨heq_of_eq, eq_of_heq⟩

private theorem samePattern_iff {A B : S → Type}
    (ρ : ∀ i, A (Γ i)) (τ : ∀ i, B (Γ i)) :
    Arrangement.SamePattern ρ τ ↔
      ∀ i j, Γ i = Γ j → (HEq (ρ i) (ρ j) ↔ HEq (τ i) (τ j)) := by
  constructor
  · intro h i j hij
    exact (cast_eq_iff_heq hij rfl (ρ i) (ρ j)).symm.trans
      ((h (Γ j) ⟨i, hij⟩ ⟨j, rfl⟩).trans (cast_eq_iff_heq hij rfl (τ i) (τ j)))
  · intro h s i j
    exact (cast_eq_iff_heq i.property j.property (ρ i.val) (ρ j.val)).trans
      ((h i.val j.val (i.property.trans j.property.symm)).trans
        (cast_eq_iff_heq i.property j.property (τ i.val) (τ j.val)).symm)

theorem exists_arrangement_of_combinedSat [DecidableEq S] (h : CombinedSat T U Γ Φ Ψ) :
    ∃ a ∈ Arrangement.enumerate Γ, SideSat T Γ (a.augment Φ) ∧
      SideSat U Γ (a.augment Ψ) := by
  obtain ⟨M, ρ, N, τ, hM, hN, _, hPattern⟩ := equicardinalSat_of_combinedSat h
  obtain ⟨a, ha, hρ⟩ := Arrangement.exists_mem_enumerate_realizes ρ
  have same := (samePattern_iff ρ τ).2 hPattern
  have hτ : a.Realizes τ := fun s i j => (hρ s i j).trans (same s i j)
  exact ⟨a, ha, ⟨M, ρ, (satisfies_augment_iff a).2 ⟨hM, hρ⟩⟩,
    ⟨N, τ, (satisfies_augment_iff a).2 ⟨hN, hτ⟩⟩⟩

theorem combinedSat_of_satOn_arrangement [DecidableEq S] {C : S → Type} (a : Arrangement Γ)
    (left : SatOn C T Γ (a.augment Φ)) (right : SatOn C U Γ (a.augment Ψ)) :
    CombinedSat T U Γ Φ Ψ := by
  obtain ⟨M, ρ, hM, ⟨eM⟩⟩ := left
  obtain ⟨N, τ, hN, ⟨eN⟩⟩ := right
  rcases (satisfies_augment_iff a).1 hM with ⟨hM, hρ⟩
  rcases (satisfies_augment_iff a).1 hN with ⟨hN, hτ⟩
  exact combinedSat_of_equicardinalSat
    ⟨M, ρ, N, τ, hM, hN, ⟨fun s => (eN s).trans (eM s).symm⟩,
      (samePattern_iff ρ τ).1 (Arrangement.samePattern_of_realizes hρ hτ)⟩

end Silmaril.Logic.Smt.NelsonOppen.SearchProofs
