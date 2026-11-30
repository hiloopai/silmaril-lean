module

public import Silmaril.Logic.Smt.NelsonOppen.Classic.Defs
import Silmaril.Logic.Smt.NelsonOppen.Search.Thms
import Silmaril.Logic.Smt.NelsonOppen.StableInfinite.Thms

public section

namespace Silmaril.Proofs.Logic.Smt.NelsonOppen.Classic

open Silmaril.Logic.Institution.Examples
open Silmaril.Logic.Smt.NelsonOppen
open Silmaril.Logic.Smt.NelsonOppen.Classic
open Silmaril.Logic.Smt.NelsonOppen.StableInfinite (QuantifierFree StablyInfinite language)

theorem holds_nonemptySentence_iff {Sg : FOL.Signature} (s : Sg.S) (M : FOL.Structure Sg) :
    (nonemptySentence s).Holds M ↔ Nonempty (M.carrier s) := by
  classical
  change (¬ ∀ v : Fin 1 → M.carrier s, (∀ i : Fin 0, _) → ¬ True) ↔ _
  constructor
  · intro h
    by_contra hn
    exact h fun v _ _ => hn ⟨v 0⟩
  · rintro ⟨x⟩ h
    exact h (fun _ => x) (fun i => i.elim0) trivial

theorem satisfies_nonemptyTheory_iff {S : Type} {L : Language S} {k : Nat} {Γ : Fin k → S}
    (s : S) (T : Set (FOL.Sentence L.toFOL)) (Φ : List (FOL.Formula L.toFOL Γ))
    (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Γ i)) :
    Satisfies (nonemptyTheory s T) Φ M ρ ↔ Nonempty (M.carrier s) ∧ Satisfies T Φ M ρ := by
  constructor
  · intro ⟨hT, hΦ⟩
    exact ⟨(holds_nonemptySentence_iff s M).1 (hT _ (Set.mem_insert _ _)),
      fun σ hσ => hT σ (Set.mem_insert_of_mem _ hσ), hΦ⟩
  · intro ⟨hne, hT, hΦ⟩
    refine ⟨fun σ hσ => ?_, hΦ⟩
    rcases Set.mem_insert_iff.mp hσ with rfl | hσ
    · exact (holds_nonemptySentence_iff s M).2 hne
    · exact hT σ hσ

theorem quantifierFree_arrangement {Sg : FOL.Signature} {k : Nat} {Γ : Fin k → Sg.S}
    [DecidableEq Sg.S] (a : Arrangement Γ) :
    QuantifierFree (a.formula : FOL.Formula Sg Γ) := by
  have literal (p : Arrangement.Pair Γ) : QuantifierFree
      (a.literal (Sg := Sg) ⟨p.val.1, p.property⟩ ⟨p.val.2, rfl⟩) := by
    unfold Arrangement.literal
    split <;> exact trivial
  unfold Arrangement.formula
  induction Arrangement.pairs Γ with
  | nil => exact trivial
  | cons p ps ih => exact ⟨literal p, ih⟩

variable {S : Type} {L R : Language S} {k : Nat}
  {Γ : Fin k → S} {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}
  {Φ : List (FOL.Formula L.toFOL Γ)} {Ψ : List (FOL.Formula R.toFOL Γ)}

private theorem satOn_nat [Subsingleton S] [Countable (language L.toFOL).Symbols] {s : S}
    (stable : StablyInfinite s T) (Φ : List (FOL.Formula L.toFOL Γ))
    (qf : ∀ φ ∈ Φ, QuantifierFree φ) (sat : ClassicalSideSat s T Γ Φ) :
    SatOn (fun _ => ℕ) (nonemptyTheory s T) Γ Φ := by
  obtain ⟨M, ρ, hM⟩ := sat
  have hClassical := (satisfies_nonemptyTheory_iff s T Φ M ρ).1 hM
  let _ : Subsingleton L.toFOL.S := ‹Subsingleton S›
  obtain ⟨N, τ, hNat, hN⟩ :=
    StableInfinite.natModelProperty_of_stablyInfinite stable Φ qf ⟨M, ρ, hClassical⟩
  have hNonempty : Nonempty (N.carrier s) := ⟨(Equiv.cast (hNat s)).symm 0⟩
  exact ⟨N, τ, (satisfies_nonemptyTheory_iff s T Φ N τ).2 ⟨hNonempty, hN⟩,
    ⟨fun t => Equiv.cast (hNat t)⟩⟩

private theorem quantifierFree_augment [DecidableEq S]
    (a : Arrangement Γ) (qf : ∀ φ ∈ Φ, QuantifierFree φ) :
    ∀ φ ∈ a.augment Φ, QuantifierFree φ := by
  let _ : DecidableEq L.toFOL.S := ‹DecidableEq S›
  intro φ hφ
  rcases List.mem_cons.mp hφ with rfl | hφ
  · exact quantifierFree_arrangement (Sg := L.toFOL) a
  · exact qf φ hφ

theorem classicalCombinedSat_iff_arrangements [Subsingleton S] [DecidableEq S]
    [Countable (language L.toFOL).Symbols] [Countable (language R.toFOL).Symbols] {s : S}
    (left : StablyInfinite s T) (right : StablyInfinite s U)
    (qfLeft : ∀ φ ∈ Φ, QuantifierFree φ) (qfRight : ∀ φ ∈ Ψ, QuantifierFree φ) :
    ClassicalCombinedSat s T U Γ Φ Ψ ↔
      ∃ a ∈ Arrangement.enumerate Γ,
        ClassicalSideSat s T Γ (a.augment Φ) ∧ ClassicalSideSat s U Γ (a.augment Ψ) := by
  refine ⟨exists_arrangement_of_combinedSat, ?_⟩
  rintro ⟨a, _, hL, hR⟩
  exact combinedSat_of_satOn_arrangement a
    (satOn_nat left _ (quantifierFree_augment a qfLeft) hL)
    (satOn_nat right _ (quantifierFree_augment a qfRight) hR)

end Silmaril.Proofs.Logic.Smt.NelsonOppen.Classic
