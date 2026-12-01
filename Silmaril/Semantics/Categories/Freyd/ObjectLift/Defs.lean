module

public import Mathlib.CategoryTheory.Category.ULift
public import Silmaril.Semantics.Categories.Thms
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-! # Freyd categories with lifted objects

Use Mathlib's object-only lift so that morphisms retain their original universe.
The product, tensor, and Freyd comparison data use the original arrows.
The definitions are opt-in, just like Mathlib's underlying category structure.
-/

@[expose] public section

namespace CategoryTheory.FreydCategory.ObjectLift

open Category Limits
open scoped MonoidalCategory

universe v₁ v₂ u₁ u₂ w

set_option backward.isDefEq.respectTransparency false

attribute [local instance] uliftCategory

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]

/-- Lift both object types of a functor and retain its original action on morphisms. -/
def functor (J : V ⥤ C) : ULift.{w} V ⥤ ULift.{w} C :=
  ULift.downFunctor ⋙ J ⋙ ULift.upFunctor

instance (J : V ⥤ C) [J.Faithful] : (functor.{v₁, v₂, u₁, u₂, w} J).Faithful where
  map_injective {X Y} {_ _} h := J.map_injective (X := X.down) (Y := Y.down) h

/-- Retain all tensor operations while changing the universe of objects. -/
@[instance_reducible]
def tensor [MonoidalCategoryStruct C] : MonoidalCategoryStruct (ULift.{w} C) where
  tensorObj X Y := .up (X.down ⊗ Y.down)
  whiskerLeft X {_ _} f := X.down ◁ f
  whiskerRight {X₁ X₂} f Y := @MonoidalCategoryStruct.whiskerRight C _ _ X₁.down X₂.down f Y.down
  tensorHom {_ _ _ _} f g := f ⊗ₘ g
  tensorUnit := .up (𝟙_ C)
  associator X Y Z := ULift.upFunctor.mapIso (α_ X.down Y.down Z.down)
  leftUnitor X := ULift.upFunctor.mapIso (λ_ X.down)
  rightUnitor X := ULift.upFunctor.mapIso (ρ_ X.down)

@[instance_reducible]
def monoidal [MonoidalCategory C] : MonoidalCategory (ULift.{w} C) where
  toMonoidalCategoryStruct := tensor
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g :=
    @MonoidalCategory.tensorHom_def C _ _ X₁.down Y₁.down X₂.down Y₂.down f g
  id_tensorHom_id X Y := MonoidalCategory.id_tensorHom_id X.down Y.down
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ :=
    @MonoidalCategory.tensorHom_comp_tensorHom C _ _ X₁.down Y₁.down Z₁.down X₂.down
      Y₂.down Z₂.down f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := MonoidalCategory.whiskerLeft_id X.down Y.down
  id_whiskerRight X Y := MonoidalCategory.id_whiskerRight X.down Y.down
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ :=
    @MonoidalCategory.associator_naturality C _ _ X₁.down X₂.down X₃.down Y₁.down
      Y₂.down Y₃.down f₁ f₂ f₃
  leftUnitor_naturality {X Y} f := @MonoidalCategory.leftUnitor_naturality C _ _ X.down Y.down f
  rightUnitor_naturality {X Y} f := @MonoidalCategory.rightUnitor_naturality C _ _ X.down Y.down f
  pentagon W X Y Z := MonoidalCategory.pentagon W.down X.down Y.down Z.down
  triangle X Y := MonoidalCategory.triangle X.down Y.down

attribute [local instance] monoidal

@[instance_reducible]
def cartesian [CartesianMonoidalCategory C] : CartesianMonoidalCategory (ULift.{w} C) where
  toMonoidalCategory := monoidal
  isTerminalTensorUnit := IsTerminal.ofUniqueHom
    (fun X => CartesianMonoidalCategory.toUnit X.down)
    (fun _ f => CartesianMonoidalCategory.toUnit_unique f _)
  fst X Y := CartesianMonoidalCategory.fst X.down Y.down
  snd X Y := CartesianMonoidalCategory.snd X.down Y.down
  fst_def X Y := CartesianMonoidalCategory.fst_def X.down Y.down
  snd_def X Y := CartesianMonoidalCategory.snd_def X.down Y.down
  tensorProductIsBinaryProduct X Y :=
    let h := CartesianMonoidalCategory.tensorProductIsBinaryProduct X.down Y.down
    BinaryFan.isLimitMk
      (fun s => BinaryFan.IsLimit.lift h s.fst s.snd)
      (fun s => BinaryFan.IsLimit.lift_fst h s.fst s.snd)
      (fun s => BinaryFan.IsLimit.lift_snd h s.fst s.snd)
      (fun s _ l r => BinaryFan.IsLimit.hom_ext h
        (l.trans (BinaryFan.IsLimit.lift_fst h s.fst s.snd).symm)
        (r.trans (BinaryFan.IsLimit.lift_snd h s.fst s.snd).symm))

attribute [local instance] cartesian

@[instance_reducible]
def symmetric [CartesianMonoidalCategory C] [SymmetricCategory C] :
    SymmetricCategory (ULift.{w} C) where
  braiding X Y := ULift.upFunctor.mapIso (BraidedCategory.braiding X.down Y.down)
  braiding_naturality_right X {Y Z} f :=
    @BraidedCategory.braiding_naturality_right C _ _ _ X.down Y.down Z.down f
  braiding_naturality_left {X Y} f Z :=
    @BraidedCategory.braiding_naturality_left C _ _ _ X.down Y.down f Z.down
  hexagon_forward X Y Z := BraidedCategory.hexagon_forward X.down Y.down Z.down
  hexagon_reverse X Y Z := BraidedCategory.hexagon_reverse X.down Y.down Z.down
  symmetry X Y := SymmetricCategory.symmetry X.down Y.down

@[instance_reducible]
def premonoidal [PremonoidalCategory C] : PremonoidalCategory (ULift.{w} C) where
  toMonoidalCategoryStruct := tensor
  tensorHom_def {X Y X' Y'} f g :=
    @PremonoidalCategory.tensorHom_def C _ _ X.down Y.down X'.down Y'.down f g
  whiskerLeft_id X Y := PremonoidalCategory.whiskerLeft_id X.down Y.down
  whiskerLeft_comp X {Y Z W} f g :=
    @PremonoidalCategory.whiskerLeft_comp C _ _ X.down Y.down Z.down W.down f g
  id_whiskerRight X Y := PremonoidalCategory.id_whiskerRight X.down Y.down
  comp_whiskerRight {X Y Z} f g W :=
    @PremonoidalCategory.comp_whiskerRight C _ _ X.down Y.down Z.down f g W.down
  associator_central X Y Z :=
    let h := PremonoidalCategory.associator_central X.down Y.down Z.down
    ⟨fun {_ _} g => h.1 g, fun {_ _} g => h.2 g⟩
  leftUnitor_central X :=
    let h := PremonoidalCategory.leftUnitor_central X.down
    ⟨fun {_ _} g => h.1 g, fun {_ _} g => h.2 g⟩
  rightUnitor_central X :=
    let h := PremonoidalCategory.rightUnitor_central X.down
    ⟨fun {_ _} g => h.1 g, fun {_ _} g => h.2 g⟩
  associator_naturality_left {X Y} f Z W :=
    @PremonoidalCategory.associator_naturality_left C _ _ X.down Y.down f Z.down W.down
  associator_naturality_middle X {Y Z} f W :=
    @PremonoidalCategory.associator_naturality_middle C _ _ X.down Y.down Z.down f W.down
  associator_naturality_right X Y {Z W} f :=
    @PremonoidalCategory.associator_naturality_right C _ _ X.down Y.down Z.down W.down f
  leftUnitor_naturality {X Y} f := @PremonoidalCategory.leftUnitor_naturality C _ _ X.down Y.down f
  rightUnitor_naturality {X Y} f := @PremonoidalCategory.rightUnitor_naturality C _ _ X.down Y.down f
  pentagon W X Y Z := PremonoidalCategory.pentagon W.down X.down Y.down Z.down
  triangle X Y := PremonoidalCategory.triangle X.down Y.down

attribute [local instance] premonoidal

@[instance_reducible]
def symmetricPremonoidal [PremonoidalCategory C] [SymmetricPremonoidalCategory C] :
    SymmetricPremonoidalCategory (ULift.{w} C) where
  braiding X Y := ULift.upFunctor.mapIso (BraidedPremonoidalCategory.braiding X.down Y.down)
  naturality_left {X Y} f Z :=
    @BraidedPremonoidalCategory.naturality_left C _ _ _ X.down Y.down f Z.down
  naturality_right X {Y Z} f :=
    @BraidedPremonoidalCategory.naturality_right C _ _ _ X.down Y.down Z.down f
  hexagon_forward X Y Z := BraidedPremonoidalCategory.hexagon_forward X.down Y.down Z.down
  hexagon_reverse X Y Z := BraidedPremonoidalCategory.hexagon_reverse X.down Y.down Z.down
  braiding_central X Y :=
    let h := BraidedPremonoidalCategory.braiding_central X.down Y.down
    ⟨fun {_ _} g => h.1 g, fun {_ _} g => h.2 g⟩
  symmetry X Y := SymmetricPremonoidalCategory.symmetry X.down Y.down

attribute [local instance] symmetric symmetricPremonoidal

variable [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C] (J : V ⥤ C) [FreydCategory J]

/-- The lifted inclusion has the same comparison arrows and remains bijective on objects. -/
@[instance_reducible]
def freyd : FreydCategory (functor.{v₁, v₂, u₁, u₂, w} J) where
  unitIso := ULift.upFunctor.mapIso (Functor.StrongPremonoidal.unitIso (J := J))
  tensorIso X Y := ULift.upFunctor.mapIso (Functor.StrongPremonoidal.tensorIso (J := J) X.down Y.down)
  tensor_naturality_left {X Y} f Z :=
    @Functor.StrongPremonoidal.tensor_naturality_left V C _ _ _ _ J _ X.down Y.down f Z.down
  tensor_naturality_right X {Y Z} f :=
    @Functor.StrongPremonoidal.tensor_naturality_right V C _ _ _ _ J _ X.down Y.down Z.down f
  associativity X Y Z := Functor.StrongPremonoidal.associativity (J := J) X.down Y.down Z.down
  left_unitality X := Functor.StrongPremonoidal.left_unitality (J := J) X.down
  right_unitality X := Functor.StrongPremonoidal.right_unitality (J := J) X.down
  map_central {X Y} f :=
    let h := @Functor.StrongPremonoidal.map_central V C _ _ _ _ J _ X.down Y.down f
    ⟨fun {_ _} g => h.1 g, fun {_ _} g => h.2 g⟩
  braiding X Y := Functor.StrongSymmetricPremonoidal.braiding (J := J) X.down Y.down
  obj_bijective :=
    ⟨fun {X Y} h => congrArg ULift.up
        ((FreydCategory.obj_bijective (J := J)).1 (a₁ := X.down) (a₂ := Y.down)
          (congrArg ULift.down h)),
      fun Y => by
        obtain ⟨X, h⟩ := (FreydCategory.obj_bijective (J := J)).2 Y.down
        exact ⟨.up X, congrArg ULift.up h⟩⟩

attribute [local instance] freyd

theorem centralUnit [CentralUnit J] : CentralUnit (functor.{v₁, v₂, u₁, u₂, w} J) :=
  let h := CentralUnit.unit_central (J := J)
  ⟨⟨fun {_ _} g => h.1 g, fun {_ _} g => h.2 g⟩⟩

/-- An equality-induced tensor comparison stays equality-induced after lifting. -/
theorem sharedTensor (X Y : ULift.{w} V)
    (h : J.obj X.down ⊗ J.obj Y.down = J.obj (X.down ⊗ Y.down))
    (e : Functor.StrongPremonoidal.tensorIso (J := J) X.down Y.down = eqToIso h) :
    Functor.StrongPremonoidal.tensorIso (J := functor.{v₁, v₂, u₁, u₂, w} J) X Y =
      eqToIso (congrArg ULift.up h) :=
  (congrArg ULift.upFunctor.mapIso e).trans (eqToIso_map ULift.upFunctor h)

omit [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [FreydCategory J] in
theorem preservesFiniteCoproducts [PreservesFiniteCoproducts J] :
    PreservesFiniteCoproducts (functor.{v₁, v₂, u₁, u₂, w} J) :=
  let F : ULift.{w} V ⥤ V := ULift.downFunctor
  let G : C ⥤ ULift.{w} C := ULift.upFunctor
  letI : F.IsEquivalence := Equivalence.isEquivalence_inverse (ULift.equivalence (C := V))
  letI : G.IsEquivalence := Equivalence.isEquivalence_functor (ULift.equivalence (C := C))
  ⟨fun n => letI := PreservesFiniteCoproducts.preserves (F := J) n
            inferInstanceAs (PreservesColimitsOfShape (Discrete (Fin n)) (F ⋙ J ⋙ G))⟩

section Coproducts

variable {D : Type u₂} [Category.{v₂} D]

/-- Lift finite coproduct existence through the object equivalence. -/
theorem finiteCoproducts [HasFiniteCoproducts D] : HasFiniteCoproducts (ULift.{w} D) :=
  ⟨fun _ => Adjunction.hasColimitsOfShape_of_equivalence
    (ULift.equivalence (C := D)).inverse⟩

attribute [local instance] finiteCoproducts

/-- Compare the two selected binary coproducts using their injections. -/
noncomputable def coprodIso [HasFiniteCoproducts D] (X Y : ULift.{w} D) :
    X.down ⨿ Y.down ≅ (X ⨿ Y).down :=
  let F := (ULift.equivalence (C := D)).inverse
  PreservesColimitPair.iso F X Y

/-- Run the original iterator after translating its result/state coproduct. -/
@[instance_reducible]
noncomputable def iteration [HasFiniteCoproducts D] [Iteration D] : Iteration (ULift.{w} D) where
  iterate {X Y} f := iterate (X := X.down) (Y := Y.down) (f ≫ (coprodIso Y X).inv)

end Coproducts

end CategoryTheory.FreydCategory.ObjectLift
