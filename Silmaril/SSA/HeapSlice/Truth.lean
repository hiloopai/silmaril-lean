module

public import Silmaril.SSA.HeapSlice.Limits
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs

/-! # Truth values over a nominal base, after Neel Krishnaswami (§2.6) -/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

variable {A W : Type} [Nominal A W] {X Y Z : Family A W}

/-- Two truth values in each fibre. Renaming transports only the footprint. -/
@[implicit_reducible] def omega (A W : Type) [Nominal A W] : Family A W where
  carrier := W × Bool
  nominal := {
    smul π v := (π • v.1, v.2)
    one_smul _ := Prod.ext (one_smul _ _) rfl
    mul_smul π σ _ := Prod.ext (mul_smul π σ _) rfl
    exists_supports v := by
      obtain ⟨s, h⟩ := Nominal.exists_supports (𝔸 := A) v.1
      exact ⟨s, fun π e => Prod.ext (h π e) rfl⟩ }
  fp := Prod.fst
  fp_smul _ _ := rfl

def truth (A W : Type) [Nominal A W] : base A W ⟶ omega A W :=
  ⟨fun h => (h, true), fun _ _ => rfl, fun _ => rfl⟩

def test (c : X ⟶ omega A W) : Predicate X where
  holds x := (c x).2 = true
  rename π x h := by rw [Hom.map_smul]; exact h

/-- The characteristic map of an invariant predicate. -/
noncomputable def characteristic (P : Predicate X) : X ⟶ omega A W := by
  classical
  exact ⟨fun x => (X.fp x, decide (P x)),
    fun π x => Prod.ext (X.fp_smul π x) (by change decide (P (π • x)) = decide (P x); simp),
    fun _ => rfl⟩

@[simp] theorem test_characteristic (P : Predicate X) : test (characteristic P) = P := by
  apply Predicate.ext
  intro x; simp [test, characteristic]

theorem test_injective : Function.Injective (test (X := X)) := by
  intro c d h
  exact Hom.ext fun x => Prod.ext ((Hom.map_fp c x).trans (Hom.map_fp d x).symm)
    (Bool.eq_iff_iff.mpr (show test c x ↔ test d x by rw [h]))

/-- At the terminal object these are exactly invariant sets of heaps. -/
noncomputable def truthValues (X : Family A W) : (X ⟶ omega A W) ≃ Predicate X where
  toFun := test
  invFun := characteristic
  left_inv _ := test_injective (test_characteristic _)
  right_inv := test_characteristic

/-- Any unary Boolean operation acts within each fibre. -/
def unary (A W : Type) [Nominal A W] (op : Bool → Bool) : omega A W ⟶ omega A W :=
  ⟨fun p => (p.1, op p.2), fun _ _ => rfl, fun _ => rfl⟩

/-- Any binary Boolean operation, including conjunction and implication. -/
def binary (A W : Type) [Nominal A W] (op : Bool → Bool → Bool) :
    product (omega A W) (omega A W) ⟶ omega A W :=
  ⟨fun p => (p.fp, op p.fst.2 p.snd.2), fun _ _ => rfl, fun _ => rfl⟩

/-- Factor through an arbitrary monomorphism from containment in its image. -/
noncomputable def liftThrough (m : X ⟶ Z) [Mono m] (f : Y ⟶ Z) (h : ∀ y, Predicate.range m (f y)) :
    Y ⟶ X where
  toFun y := (h y).choose
  map_smul π y := by
    apply injective_of_mono m
    erw [Hom.map_smul m, (h _).choose_spec, (h _).choose_spec, Hom.map_smul]
  map_fp y := by erw [← Hom.map_fp m, (h _).choose_spec, Hom.map_fp]

theorem liftThrough_comp (m : X ⟶ Z) [Mono m] (f : Y ⟶ Z) (h : ∀ y, Predicate.range m (f y)) :
    liftThrough m f h ≫ m = f :=
  Hom.ext fun y => (h y).choose_spec

end Silmaril.SSA.HeapSlice
