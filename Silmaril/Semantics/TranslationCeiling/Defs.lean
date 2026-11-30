module

public import Mathlib.Basic.Rel

@[expose] public section

namespace Silmaril.Semantics.TranslationCeiling

variable {A B : Type*}

/-- Every syntactic pair admitted by the profile meets the semantic ceiling. -/
def SoundOn (P V R : SetRel A B) : Prop := P ⊓ R ≤ V

/-- The syntax accepts every pair that meets the ceiling within the profile. -/
def CompleteOn (P V R : SetRel A B) : Prop := P ⊓ V ≤ R

/-- Some permitted syntactic relation is sound and contains a pair in the
profile, for the fixed semantic ceiling. -/
def Nontrivial (P V : SetRel A B) (Permitted : SetRel A B → Prop) : Prop :=
  ∃ R, Permitted R ∧ SoundOn P V R ∧ P ⊓ R ≠ ⊥

/-- Forward inclusion of finite observations for each admitted scenario. The
caller chooses both the scenario and the common observation type, including
any reduct of the underlying executions. -/
def ObservationRefines {Input Obs : Type*} (ready : A → B → Input → Prop)
    (source : A → Input → Set Obs) (target : B → Input → Set Obs) : SetRel A B :=
  {p | ∀ i, ready p.1 p.2 i → source p.1 i ⊆ target p.2 i}

end Silmaril.Semantics.TranslationCeiling
