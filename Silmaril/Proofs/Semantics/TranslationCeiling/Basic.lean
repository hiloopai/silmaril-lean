module

public import Silmaril.Semantics.TranslationCeiling.Defs

public section

namespace Silmaril.Proofs.Semantics.TranslationCeiling

open Silmaril.Semantics.TranslationCeiling

theorem observation_comp_le {A B C Input Obs : Type*}
    {ab : A → B → Input → Prop} {bc : B → C → Input → Prop} {ac : A → C → Input → Prop}
    {source : A → Input → Set Obs} {middleIn middleOut : B → Input → Set Obs}
    {target : C → Input → Set Obs}
    (propagate : ∀ a b c i, ac a c i → ab a b i ∧ bc b c i)
    (middle : ∀ b i, middleOut b i ⊆ middleIn b i) :
    (ObservationRefines ab source middleOut).comp (ObservationRefines bc middleIn target) ≤
      ObservationRefines ac source target := by
  rintro ⟨a, c⟩ ⟨b, hab, hbc⟩ i ready o observed
  obtain ⟨readyAB, readyBC⟩ := propagate a b c i ready
  exact hbc i readyBC (middle b i (hab i readyAB observed))

end Silmaril.Proofs.Semantics.TranslationCeiling
