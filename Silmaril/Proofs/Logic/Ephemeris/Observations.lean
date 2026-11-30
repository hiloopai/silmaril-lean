module

public import Silmaril.Logic.Ephemeris.Defs
public import Silmaril.Logic.Fragments.Institution.Thms
import Silmaril.Proofs.Logic.Ephemeris.Transport

@[expose] public section

namespace Silmaril.Logic.Ephemeris.Proofs

open CategoryTheory Silmaril.Logic.Institution Silmaril.Logic.Fragments

variable {A B C TT UT1 : Type}

theorem observationAtomCorridor_id (A TT UT1 : Type) :
    observationAtomCorridor (TT := TT) (UT1 := UT1) (id : A → A) =
      𝟙 (observationAtomRoom A TT UT1) := by
  apply Room.hom_ext
  · funext a
    cases a with
    | legacy a => cases a <;> rfl
    | inRegion query _ => cases query <;> rfl
  · exact congrArg (fun c : atomRoom A TT UT1 ⟶ atomRoom A TT UT1 => c.mod)
      (atomCorridor_id A TT UT1)

theorem observationAtomCorridor_comp (f : A → B) (g : B → C) :
    observationAtomCorridor (TT := TT) (UT1 := UT1) (g ∘ f) =
      observationAtomCorridor f ≫ observationAtomCorridor g := by
  apply Room.hom_ext
  · funext a
    cases a with
    | legacy a => cases a <;> rfl
    | inRegion query _ => cases query <;> rfl
  · exact congrArg (fun c : atomRoom A TT UT1 ⟶ atomRoom C TT UT1 => c.mod)
      (atomCorridor_comp f g)

theorem observationEmbedding_naturality (f : A → B) :
    corridor f ≫ observationEmbedding B TT UT1 =
      observationEmbedding A TT UT1 ≫ observationCorridor f := by
  let F := conjunctionNegation
  change F.corridor (atomCorridor f) ≫ F.corridor (observationAtomEmbedding B TT UT1) =
    F.corridor (observationAtomEmbedding A TT UT1) ≫ F.corridor (observationAtomCorridor f)
  rw [← F.corridor_comp, ← F.corridor_comp]
  rfl

end Silmaril.Logic.Ephemeris.Proofs
