module

public import Silmaril.SSA.HeapSlice.Adjunction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Cartesian closure of the nominal slice

Neel Krishnaswami, `notes/heap-monad.md` §§2.5–6. Taking the
diagonal relation as the split gives the product and exponential
within each fibre. These are distinct from the separating operations.
-/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

open Limits

variable {A W : Type} [Nominal A W]

/-- One element per footprint. -/
@[implicit_reducible] def base (A W : Type) [Nominal A W] : Family A W where
  carrier := W
  fp := id
  fp_smul _ _ := rfl

def footprint (X : Family A W) : X ⟶ base A W := ⟨X.fp, X.fp_smul, fun _ => rfl⟩

theorem eq_footprint (X : Family A W) (f : X ⟶ base A W) : f = footprint X :=
  Hom.ext fun x => Hom.map_fp f x

def terminal (A W : Type) [Nominal A W] : IsTerminal (base A W) :=
  IsTerminal.ofUniqueHom footprint eq_footprint

/-- All three footprints must coincide. -/
abbrev diagonal (A W : Type) [Nominal A W] : Split A W :=
  ⟨fun h g w => h = w ∧ g = w, fun h k => h.1.symm.trans k.1,
    fun π _ _ _ h => ⟨congrArg (π • ·) h.1, congrArg (π • ·) h.2⟩⟩

abbrev product (X Y : Family A W) := (diagonal A W).tensor X Y
abbrev exponential (X Y : Family A W) := (diagonal A W).wand X Y

variable (X Y : Family A W)

def fst : product X Y ⟶ X := ⟨Split.Pair.fst, fun _ _ => rfl, fun p => p.join.1⟩
def snd : product X Y ⟶ Y := ⟨Split.Pair.snd, fun _ _ => rfl, fun p => p.join.2⟩

def lift {Z : Family A W} (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ product X Y :=
  ⟨fun z => ⟨f z, g z, Z.fp z, Hom.map_fp f z, Hom.map_fp g z⟩,
    fun π z => Split.Pair.ext (Hom.map_smul f π z) (Hom.map_smul g π z), fun _ => rfl⟩

theorem prod_ext {Z : Family A W} {f g : Z ⟶ product X Y}
    (h : f ≫ fst X Y = g ≫ fst X Y) (k : f ≫ snd X Y = g ≫ snd X Y) : f = g :=
  Hom.ext fun z => Split.Pair.ext (congrArg (fun j : Z ⟶ X => j z) h)
    (congrArg (fun j : Z ⟶ Y => j z) k)

def productCone : LimitCone (Limits.pair X Y) where
  cone := BinaryFan.mk (fst X Y) (snd X Y)
  isLimit := BinaryFan.IsLimit.mk _ (lift X Y) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ h k => prod_ext X Y h k)

/-- Explicit choice, kept separate from the default separation instances. -/
@[instance_reducible] def cartesian (A W : Type) [Nominal A W] : CartesianMonoidalCategory (Family A W) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts ⟨_, terminal A W⟩ productCone

/-- The right adjoint is the finitely supported family of functions within a fibre. -/
@[instance_reducible] def cartesianClosed (A W : Type) [Nominal A W] :
    @MonoidalClosed (Family A W) _ (cartesian A W).toMonoidalCategory := by
  letI := cartesian A W
  letI : BraidedCategory (Family A W) := .ofCartesianMonoidalCategory
  exact ⟨fun X => ⟨(diagonal A W).internalHom X, ((diagonal A W).adjunction X).ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight X).symm⟩⟩

end Silmaril.SSA.HeapSlice
