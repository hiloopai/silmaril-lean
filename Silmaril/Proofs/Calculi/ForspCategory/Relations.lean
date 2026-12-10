module

public import Silmaril.Calculi.ForspCategory.Thms

public section
namespace Silmaril.Calculi.ForspCategory.Proofs

open ForspTyped.Partial

variable {S D P W : Type}

theorem after_seq (f g : Transformer S D P W) (a c : Outcome S D P W) :
    after (seq f g) a c ↔ ∃ b, after f a b ∧ after g b c := by
  cases a with
  | ok st => rfl
  | error e =>
    exact ⟨fun h => ⟨.error e, rfl, h⟩, fun ⟨b, hb, hc⟩ => by
      change b = .error e at hb
      subst b
      exact hc⟩

end Silmaril.Calculi.ForspCategory.Proofs
