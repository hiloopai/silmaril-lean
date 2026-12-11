module

public import Silmaril.Calculi.ForspTypedCategory.Realization.Defs

/-! # Composition of the uniquely determined representatives -/

namespace Silmaril.Calculi.ForspTypedCategory.Proofs

open CategoryTheory ForspTyped Forsp.Reference

variable {A B C : Interface}

private theorem unique (f : A ⟶ B) (x : Realization A) (y : Realization B)
    (hp : f.act x.point = y.point)
    (hs : Partial.denote rules (Forsp.graph handler) f.erase x.store (.ok y.store)) :
    lift f x = y := by
  have he := Except.ok.inj ((transport_iff f (.refl _) x _).mp hs)
  change (lift f x).point = y.point at hp
  change y.store = (lift f x).store at he
  generalize lift f x = w at *
  cases w; cases y; cases hp; cases he; rfl

public theorem lift_id (x : Realization A) : lift (𝟙 A) x = x :=
  unique _ _ _ rfl rfl

public theorem lift_comp (f : A ⟶ B) (g : B ⟶ C) (x : Realization A) :
    lift (f ≫ g) x = lift g (lift f x) := by
  apply unique _ _ _ rfl
  rw [partial_comp]
  exact ⟨.ok (lift f x).store, (transport_iff f (.refl _) x _).mpr rfl,
    (transport_iff g (.refl _) (lift f x) _).mpr rfl⟩

end Silmaril.Calculi.ForspTypedCategory.Proofs
