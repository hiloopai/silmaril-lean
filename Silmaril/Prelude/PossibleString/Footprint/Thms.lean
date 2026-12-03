module
public import Silmaril.Prelude.PossibleString.Footprint.Defs
@[expose] public section
namespace Silmaril.PossibleString.Footprint
theorem union_subset_iff {a b c : Footprint} : union a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  constructor
  · intro h; exact ⟨fun i hi => h (Or.inl hi), fun i hi => h (Or.inr hi)⟩
  · rintro ⟨ha, hb⟩ i hi; exact hi.elim (fun h => ha h) (fun h => hb h)
theorem inter_subset_left (a b : Footprint) : inter a b ≤ a := by intro i hi; exact hi.1
theorem inter_subset_right (a b : Footprint) : inter a b ≤ b := by intro i hi; exact hi.2
end Silmaril.PossibleString.Footprint
