module

public import Silmaril.SSA.HeapSlice.Limits
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered

/-! # Small colimits of nominal families

New proofs for Neel Krishnaswami, *A commutative state monad over heaps*,
`notes/heap-monad.md` §§2.1, 6, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
Only a nominal base is needed here. -/

@[expose] public section

namespace Silmaril.SSA.HeapAccessible

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
variable {A H J : Type} [Nominal A H] [SmallCategory J] (F : J ⥤ Family A H)

/-- Forget the action and footprint on the carriers. -/
def toTypes (A H : Type) [Nominal A H] : Family A H ⥤ Type where
  obj X := X.carrier
  map f := ↾f.toFun
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev diagram := F ⋙ toTypes A H

abbrev elements := (diagram F).ColimitType

def put (j : J) (x : F.obj j) : elements F := (diagram F).ιColimitType j x

theorem put_map {i j : J} (u : i ⟶ j) (x : F.obj i) : put F j (F.map u x) = put F i x :=
  (diagram F).ιColimitType_map u x

theorem exists_put (z : elements F) : ∃ j x, put F j x = z :=
  (diagram F).ιColimitType_jointly_surjective z

/-- The nominal action descends through the ordinary Set colimit. -/
def rename (π : FinPerm A) : elements F → elements F :=
  (diagram F).descColimitType {
    pt := elements F
    ι j x := put F j (π • (show (F.obj j).carrier from x))
    ι_naturality u := funext fun x =>
      (congrArg (put F _) (Hom.map_smul (F.map u) π x).symm).trans (put_map F u _) }

def footprint : elements F → H :=
  (diagram F).descColimitType {
    pt := H
    ι j := (F.obj j).fp
    ι_naturality u := funext fun x => Hom.map_fp (F.map u) x }

instance : Nominal A (elements F) where
  smul := rename F
  one_smul z := by
    obtain ⟨j, x, rfl⟩ := exists_put F z
    exact congrArg (put F j) (one_smul (FinPerm A) x)
  mul_smul π ρ z := by
    obtain ⟨j, x, rfl⟩ := exists_put F z
    exact congrArg (put F j) (mul_smul π ρ x)
  exists_supports z := by
    obtain ⟨j, x, rfl⟩ := exists_put F z
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := A) x
    exact ⟨s, fun π h => congrArg (put F j) (hs π h)⟩

@[implicit_reducible] def apex : Family A H where
  carrier := elements F
  fp := footprint F
  fp_smul π z := by
    obtain ⟨j, x, rfl⟩ := exists_put F z
    exact (F.obj j).fp_smul π x

def leg (j : J) : Hom (F.obj j) (apex F) := ⟨put F j, fun _ _ => rfl, fun _ => rfl⟩

def sliceCocone : Cocone F where
  pt := apex F
  ι := { app := leg F, naturality := fun _ _ u => Hom.ext (put_map F u) }

def underlying (c : Cocone F) : (diagram F).CoconeTypes where
  pt := c.pt.carrier
  ι j := (c.ι.app j).toFun
  ι_naturality u := funext (HeapSlice.congr_apply (c.w u))

def descend (c : Cocone F) : Hom (apex F) c.pt where
  toFun := (diagram F).descColimitType (underlying F c)
  map_smul π z := by
    obtain ⟨j, x, rfl⟩ := exists_put F z
    exact Hom.map_smul (c.ι.app j) π x
  map_fp z := by
    obtain ⟨j, x, rfl⟩ := exists_put F z
    exact Hom.map_fp (c.ι.app j) x

def sliceColimit : IsColimit (sliceCocone F) where
  desc := descend F
  fac _ _ := rfl
  uniq c m e := Hom.ext fun z => by
    obtain ⟨j, x, rfl⟩ := exists_put F z
    exact HeapSlice.congr_apply (e j) x

/-- All small colimits exist in the nominal slice. -/
theorem hasColimits (A H : Type) [Nominal A H] : HasColimitsOfSize.{0, 0} (Family A H) :=
  ⟨fun _ _ => ⟨fun D => ⟨⟨sliceCocone D, sliceColimit D⟩⟩⟩⟩

theorem put_eq [IsFiltered J] {i : J} (x y : F.obj i) :
    put F i x = put F i y ↔ ∃ (j : J) (f : i ⟶ j), F.map f x = F.map f y :=
  (diagram F).ιColimitType_eq_iff_of_isFiltered' x y

variable {X Y : Family A H}

/-- The inverse function of a bijection of families respects renaming and footprints. -/
noncomputable def bijection (f : X ⟶ Y) (h : Function.Bijective f) : X ≅ Y :=
  let e := Equiv.ofBijective f h
  { hom := f
    inv := { toFun := e.symm
             map_smul π y := by
               apply e.injective
               rw [e.apply_symm_apply, show ∀ x, e (π • x) = π • e x from Hom.map_smul f π, e.apply_symm_apply]
             map_fp y := (Hom.map_fp f _).symm.trans (congrArg Y.fp (e.apply_symm_apply y)) }
    hom_inv_id := Hom.ext e.symm_apply_apply
    inv_hom_id := Hom.ext e.apply_symm_apply }

end Silmaril.SSA.HeapAccessible
