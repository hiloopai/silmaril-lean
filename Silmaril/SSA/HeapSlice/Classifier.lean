module

public import Silmaril.SSA.HeapSlice.Truth
import Silmaril.Proofs.SSA.HeapSlice.Classifier

/-! # The subobject classifier of Neel Krishnaswami's heap slice (§2.6) -/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

variable {A W : Type} [Nominal A W] {U X : Family A W}

/-- The square is a pullback precisely for the predicate given by the image. -/
theorem classifies (m : U ⟶ X) [Mono m] (c : X ⟶ omega A W) :
    IsPullback m (footprint U) c (truth A W) ↔ test c = Predicate.range m :=
  Proofs.classifies m c

/-- A classifier in Mathlib, with uniqueness for all monos. -/
noncomputable def classifier (A W : Type) [Nominal A W] : Subobject.Classifier (Family A W) where
  Ω₀ := base A W
  Ω := omega A W
  truth := truth A W
  mono_truth := mono_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  χ₀ := footprint
  χ m := characteristic (Predicate.range m)
  isPullback m := (classifies ..).mpr (test_characteristic _)
  uniq {U X} m _ {d c} h := by
    rw [eq_footprint U d] at h
    exact test_injective (((classifies ..).mp h).trans (test_characteristic _).symm)

instance : HasSubobjectClassifier (Family A W) := ⟨⟨classifier A W⟩⟩

end Silmaril.SSA.HeapSlice
