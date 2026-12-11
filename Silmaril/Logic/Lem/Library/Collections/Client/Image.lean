module

public import Silmaril.Logic.Lem.Library.Collections.Client.Image.Source
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Image

/-! # Image and the original empty-seed claim in the two Standard links and induced target theories -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Image
open Development Elaboration
attribute [local irreducible] linked prepared
noncomputable section
variable (isa : Bool)

section
variable (δ : Core.TyEnv 2) (d e : Bool) (f : (δ 0).carrier → (δ 1).carrier) (s : (δ 0).carrier → Bool)

/-- No finiteness, injectivity or decidable equality assumption on either carrier. -/
theorem image_iff (y : (δ 1).carrier) :
    applied isa δ d e f s y = true ↔ ∃ x, s x = true ∧ f x = y :=
  Proofs.image_iff isa δ d e f s y

theorem image_set : Sets.elements (applied isa δ d e f s) = f '' Sets.elements s := by
  ext y
  exact image_iff _ _ _ _ _ _ y
end

theorem holds : (goal isa).Holds := Proofs.holds isa

theorem hol4_holds (V : HOL4.FromLem.Family.Supply) :
    ((hol4 V).I.obj (adapted (linked false).development)).Entails ∅
      (HOL4.FromLem.Family.sentence V (goal false).claim.sentence) :=
  (obligation_target_iff _ ((toHOL4 V).ρ.app _) (hol4_expansive V _)).mp (holds false)

theorem isabelle_holds :
    (isabelle.I.obj (adapted (linked true).development)).Entails ∅
      (ToIsabelle.translate (goal true).claim.sentence) :=
  (obligation_target_iff _ (toIsabelle.ρ.app _) (isabelle_expansive _)).mp (holds true)

end
end Silmaril.Logic.Lem.Library.Collections.Client.Image
