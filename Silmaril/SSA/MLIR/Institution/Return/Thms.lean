module

public import Silmaril.SSA.MLIR.Institution.Return.Defs
public import Silmaril.Semantics.ModuleTranslation.Total.Thms
import Silmaril.Proofs.SSA.MLIR.Institution.Return

@[expose] public section

namespace Silmaril.MLIR.Institution.Return

open CategoryTheory Silmaril.Semantics.ModuleTranslation Silmaril.Logic.Institution

variable {withRegions : Bool} {S T U : Signature withRegions} {State : Type}

@[simp] theorem mapBlock_id (i : Index S) (b : blocks S i) : mapBlock (𝟙 S) i b = b :=
  funext fun j => (b j).map_id

theorem mapBlock_comp (f : S ⟶ T) (g : T ⟶ U) (i : Index S) (b : blocks S i) :
    mapBlock (f ≫ g) i b = mapBlock g (mapIndex f i) (mapBlock f i b) :=
  funext fun j => (b j).map_comp f g

/-- Evaluating a translated block in the target agrees with source evaluation in the reduct,
including the values computed inside isolated regions. -/
theorem mapBlock_denote (f : S ⟶ T) (i : Index S) (b : blocks S i) (M : Model T)
    (env : Assignment M.carrier (mapIndex f i).1.ty) (j : Fin i.2.length) :
    (mapBlock f i b j).denote M env = (b j).denote (M.reduct f) env :=
  (b j).denote_map f M env

@[simp] theorem blockArrow_id (S : Signature withRegions) : blockArrow (𝟙 S) = 𝟙 (total S) :=
  Proofs.bodyFunctor_id S

theorem blockArrow_comp (f : S ⟶ T) (g : T ⟶ U) :
    blockArrow (f ≫ g) = blockArrow f ≫ blockArrow g :=
  Proofs.bodyFunctor_comp f g

/-- Graphs of forward block translations assemble over the same index maps as restriction. -/
def bodyFunctor : Signature withRegions ⥤ BodyFamily.Total.{0,0} where
  obj := total
  map := blockArrow
  map_id S := blockArrow_id S
  map_comp f g := blockArrow_comp f g

@[simp] theorem Sentence.map_id (φ : Sentence S State) : φ.map (𝟙 S) = φ := by
  cases φ; simp [Sentence.map]

theorem Sentence.map_comp (f : S ⟶ T) (g : T ⟶ U) (φ : Sentence S State) :
    φ.map (f ≫ g) = (φ.map f).map g := by
  cases φ; simp [Sentence.map, Equation.map_comp]

/-- A translated return observation is satisfied by a target model exactly when the
original observation is satisfied in the source reduct. -/
theorem satisfaction (f : S ⟶ T) (M : Model T) (φ : Sentence S State) :
    (φ.map f).Holds M ↔ φ.Holds (M.reduct f) :=
  and_congr (Institution.satisfaction f M φ.result) Iff.rfl

/-- Return observations form an institution with discrete model categories. -/
def institution (State : Type) : Signature withRegions ⥤ Room.{0, 1, 1} where
  obj S := room S State
  map f := ⟨Sentence.map f, reductFunctor f, fun M => satisfaction f M.as⟩
  map_id S := Room.hom_ext (funext Sentence.map_id) (reductFunctor_id S)
  map_comp f g := Room.hom_ext (funext (Sentence.map_comp f g)) (reductFunctor_comp f g)

def classic (State : Type) : ClassicInstitution (Signature withRegions) :=
  ClassicInstitution.ofRoomFunctor (institution State)

end Silmaril.MLIR.Institution.Return
