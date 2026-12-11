module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
public import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning

/-! # Target entailment and the original expressions projected from a whole-source certificate -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
open Elaboration

variable {t : Surface.Target} {p : Standard.Prepared t} {fs : List Surface.File}
  {C : Whole.Contract} {L : Whole.Contract.Law C} {v : World}

noncomputable def goalMeaning (x : Whole.GoalTree (alignment p L) v) : x.Meaning x.claim.origin.types :=
  meaning p x.claim.origin x.saved.ns x.saved.params

theorem goalRealized (x : Whole.GoalTree (alignment p L) v) (on : v.rules.isSome) :
    x.Realized (Development.runtime x.claim.origin) (goalMeaning x) :=
  let hr := x.claim.extension.rules_eq ▸ on
  ⟨x.claim.origin.dataLaw hr, x.claim.origin.listsLaw hr, realizes p _ _ _⟩

/-- Both rooms use the designated interpretation of the same link.
The installation law of a whole-source certificate remains separate. -/
theorem targets {r : Rules} (b : DevelopmentWith r p.types fs) (x : Whole.GoalTree (alignment p L) b.world) :
    let S := Development.adapted b
    let truth := x.Holds (Development.runtime x.claim.origin) (goalMeaning x)
    (∀ V, ((Development.hol4 V).I.obj S).Entails ∅ (HOL4.FromLem.Family.sentence V x.claim.sentence) ↔ truth) ∧
      ((Development.isabelle.I.obj S).Entails ∅ (ToIsabelle.translate x.claim.sentence) ↔ truth) :=
  x.targets b (goalMeaning x) (goalRealized x (by rw [b.files.extension.rules_eq]; rfl))

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
