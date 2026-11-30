module

public import Silmaril.Semantics.TranslationCeiling.Defs
import Mathlib.Data.Set.Lattice.Indexed
import Silmaril.Proofs.Semantics.TranslationCeiling.Basic

public section

namespace Silmaril.Semantics.TranslationCeiling

variable {A B C : Type*} {P V R S : SetRel A B}

theorem completeOn_top : CompleteOn P V ⊤ := le_top

theorem soundOn_top_iff : SoundOn P V ⊤ ↔ P ≤ V := by
  simp only [SoundOn, inf_top_eq]

theorem soundOn_bot : SoundOn P V ⊥ := by
  simp only [SoundOn, inf_bot_eq, bot_le]

theorem completeOn_bot_iff : CompleteOn P V ⊥ ↔ P ⊓ V = ⊥ := le_bot_iff

theorem nontrivial_top_iff {Permitted : SetRel A B → Prop} :
    Nontrivial ⊤ V Permitted ↔ ∃ R, Permitted R ∧ SoundOn ⊤ V R ∧ R ≠ ⊥ := by
  simp only [Nontrivial, top_inf_eq]

theorem Nontrivial.inf_ne_bot {Permitted : SetRel A B → Prop}
    (h : Nontrivial P V Permitted) : P ⊓ V ≠ ⊥ := by
  obtain ⟨_, _, sound, nonempty⟩ := h
  intro empty
  exact nonempty (le_bot_iff.mp ((le_inf inf_le_left sound).trans empty.le))

/-- With unrestricted syntax, the ceiling itself can witness nontriviality. -/
theorem nontrivial_unrestricted_iff :
    Nontrivial P V (fun _ => True) ↔ P ⊓ V ≠ ⊥ :=
  ⟨Nontrivial.inf_ne_bot, fun h => ⟨V, trivial, inf_le_right, h⟩⟩

theorem SoundOn.of_le (h : SoundOn P V S) (le : R ≤ S) : SoundOn P V R :=
  (inf_le_inf_left P le).trans h

theorem CompleteOn.of_le (h : CompleteOn P V R) (le : R ≤ S) : CompleteOn P V S :=
  h.trans le

theorem SoundOn.inf_left (h : SoundOn P V R) : SoundOn P V (R ⊓ S) :=
  h.of_le inf_le_left

theorem CompleteOn.sup_left (h : CompleteOn P V R) : CompleteOn P V (R ⊔ S) :=
  h.of_le le_sup_left

theorem soundOn_sup_iff : SoundOn P V (R ⊔ S) ↔ SoundOn P V R ∧ SoundOn P V S := by
  simp only [SoundOn, inf_sup_left, sup_le_iff]

theorem completeOn_inf_iff :
    CompleteOn P V (R ⊓ S) ↔ CompleteOn P V R ∧ CompleteOn P V S :=
  le_inf_iff

/-- Both guarantees give equality of the restricted relations. -/
theorem soundOn_completeOn_iff :
    SoundOn P V R ∧ CompleteOn P V R ↔ P ⊓ R = P ⊓ V := by
  constructor
  · exact fun ⟨hs, hc⟩ => le_antisymm (le_inf inf_le_left hs) (le_inf inf_le_left hc)
  · exact fun eq => ⟨eq.le.trans inf_le_right, eq.ge.trans inf_le_right⟩

/-- Forgetting the shared witness preserves inclusion. The right side may hold
using distinct witnesses for the two checks. -/
theorem iSup_inf_le {W : Type*} (r s : W → SetRel A B) :
    (⨆ w, r w ⊓ s w) ≤ (⨆ w, r w) ⊓ (⨆ w, s w) :=
  iSup_le fun w => inf_le_inf (le_iSup r w) (le_iSup s w)

/-- The same intermediate artifact witnesses both profiled legs. -/
theorem SoundOn.comp {Q U T : SetRel B C} {W : SetRel A C}
    (left : SoundOn P V R) (right : SoundOn Q U T) (ceiling : V.comp U ≤ W) :
    (P ⊓ R).comp (Q ⊓ T) ≤ W :=
  (SetRel.comp_subset_comp left right).trans ceiling

/-- An endpoint profile may guard a composition when it recovers both leg
profiles along a common syntactic witness. -/
theorem SoundOn.comp_on {Q U T : SetRel B C} {F W : SetRel A C}
    (left : SoundOn P V R) (right : SoundOn Q U T) (ceiling : V.comp U ≤ W)
    (profiles : F ⊓ R.comp T ≤ (P ⊓ R).comp (Q ⊓ T)) :
    SoundOn F W (R.comp T) :=
  profiles.trans (left.comp right ceiling)

/-- Propagate the premises of each run and compare the two interpretations of
the same intermediate artifact and scenario. -/
theorem observation_comp_le {Input Obs : Type*}
    {ab : A → B → Input → Prop} {bc : B → C → Input → Prop} {ac : A → C → Input → Prop}
    {source : A → Input → Set Obs} {middleIn middleOut : B → Input → Set Obs}
    {target : C → Input → Set Obs}
    (propagate : ∀ a b c i, ac a c i → ab a b i ∧ bc b c i)
    (middle : ∀ b i, middleOut b i ⊆ middleIn b i) :
    (ObservationRefines ab source middleOut).comp (ObservationRefines bc middleIn target) ≤
      ObservationRefines ac source target :=
  Proofs.Semantics.TranslationCeiling.observation_comp_le propagate middle

end Silmaril.Semantics.TranslationCeiling
