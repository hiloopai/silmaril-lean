module

public import Silmaril.SSA.MLIR.Institution.Return.Defs
public import Silmaril.Semantics.ModuleTranslation.Total.Thms

public section

namespace Silmaril.MLIR.Institution.Return.Proofs

open CategoryTheory Silmaril.Semantics.ModuleTranslation.BodyFamily.Total

variable {withRegions : Bool} {S T U : Signature withRegions}

theorem bodyFunctor_id (S : Signature withRegions) :
    blockArrow (𝟙 S) = 𝟙 (total S) := by
  have same : mapBlock (𝟙 S) = fun _ b => b :=
    funext fun _ => funext fun b => funext fun j => (b j).map_id
  exact (congrArg (ofFunction (X := total S) (Y := total S) id) same).trans (ofFunction_id _)

theorem bodyFunctor_comp (f : S ⟶ T) (g : T ⟶ U) :
    blockArrow (f ≫ g) = blockArrow f ≫ blockArrow g := by
  have same : mapBlock (f ≫ g) = fun i b => mapBlock g (mapIndex f i) (mapBlock f i b) :=
    funext fun _ => funext fun b => funext fun j => (b j).map_comp f g
  exact (congrArg (ofFunction (X := total S) (Y := total U) (mapIndex g ∘ mapIndex f)) same).trans
    (ofFunction_comp (X := total S) (Y := total T) (Z := total U) (mapIndex f) (mapIndex g) (mapBlock f) (mapBlock g))

end Silmaril.MLIR.Institution.Return.Proofs
