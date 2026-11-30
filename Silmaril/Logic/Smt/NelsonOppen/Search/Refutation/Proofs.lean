module

public import Silmaril.Logic.Smt.NelsonOppen.Search.Refutation.Defs
import Silmaril.Logic.Smt.NelsonOppen.Search.Thms

public section

namespace Silmaril.Logic.Smt.NelsonOppen.RefutationProofs

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k : Nat} {Γ : Fin k → S}
  {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}
  {p : PureProblem L R Γ}

theorem checkComponent_sound
    {EL : List (FOL.Formula L.toFOL Γ) → Type}
    {ER : List (FOL.Formula R.toFOL Γ) → Type}
    (left : SoundChecker (fun Φ => ¬ SideSat T Γ Φ) EL)
    (right : SoundChecker (fun Ψ => ¬ SideSat U Γ Ψ) ER)
    {e : Option (Sum (EL p.1) (ER p.2))}
    (h : checkComponent left right p e = true) : ComponentRefuted T U p := by
  rcases e with _ | (e | e)
  · cases h
  · exact Or.inl (left.sound h)
  · exact Or.inr (right.sound h)

theorem not_combinedSat_of_refuted_arrangements [DecidableEq S]
    (h : ∀ a : Arrangement Γ, ComponentRefuted T U (arrange a p)) :
    ¬ CombinedSat T U Γ p.1 p.2 := by
  intro hs
  obtain ⟨a, _, hL, hR⟩ := exists_arrangement_of_combinedSat hs
  exact (h a).elim (fun no => no hL) (fun no => no hR)

theorem refuted_arrangements_of_not_combinedSat [DecidableEq S] {C : S → Type}
    (hL : CardinalAvailable C T) (hR : CardinalAvailable C U)
    (h : ¬ CombinedSat T U Γ p.1 p.2) (a : Arrangement Γ) :
    ComponentRefuted T U (arrange a p) := by
  classical
  by_cases hl : SideSat T Γ (a.augment p.1)
  · exact Or.inr fun hr => h (combinedSat_of_satOn_arrangement a (hL Γ _ hl) (hR Γ _ hr))
  · exact Or.inl hl

end Silmaril.Logic.Smt.NelsonOppen.RefutationProofs
