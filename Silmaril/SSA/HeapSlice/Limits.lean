module

public import Silmaril.SSA.HeapSlice.Subsets
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-! # Finite limits and monomorphisms in the nominal heap slice (§2.6) -/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

open Limits

variable {A W : Type} [Nominal A W] {X Y Z B : Family A W}

theorem congr_apply {f g : X ⟶ Y} (h : f = g) (x : X) : f x = g x :=
  congrArg (fun m : X ⟶ Y => m x) h

namespace PB

variable (f : X ⟶ Z) (g : Y ⟶ Z)

def agree : Predicate (product X Y) where
  holds p := f p.fst = g p.snd
  rename π p h := by
    change f (π • p.fst) = g (π • p.snd)
    rw [Hom.map_smul, Hom.map_smul, h]

abbrev obj := (agree f g).sub

/-- Equality of the images also forces equal footprints. -/
def mk (x : X) (y : Y) (h : f x = g y) : obj f g :=
  ⟨⟨x, y, X.fp x, rfl, by rw [← Hom.map_fp g, ← h, Hom.map_fp]⟩, h⟩

def left : obj f g ⟶ X := (agree f g).incl ≫ fst X Y
def right : obj f g ⟶ Y := (agree f g).incl ≫ snd X Y

theorem comm : left f g ≫ f = right f g ≫ g := Hom.ext fun p => p.property

def coneLift (s : PullbackCone f g) : s.pt ⟶ obj f g :=
  (agree f g).factor (lift X Y s.fst s.snd) (congr_apply s.condition)

theorem isPullback : IsPullback (left f g) (right f g) f g :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (comm f g) (coneLift f g)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ h k =>
      Hom.ext fun x => Subtype.ext (Split.Pair.ext (congr_apply h x) (congr_apply k x))))

/-- Every element of a set-theoretic pullback lifts through a categorical pullback. -/
theorem lifts {l : B ⟶ X} {r : B ⟶ Y} (pb : IsPullback l r f g) {x : X} {y : Y} (h : f x = g y) :
    ∃ b : B, l b = x ∧ r b = y :=
  ⟨pb.lift _ _ (comm f g) (mk f g x y h),
    congr_apply (pb.lift_fst _ _ (comm f g)) (mk f g x y h),
    congr_apply (pb.lift_snd _ _ (comm f g)) (mk f g x y h)⟩

end PB

instance : HasFiniteLimits (Family A W) := by
  let _ := cartesian A W
  let _ : ∀ {X Y Z : Family A W} {f : X ⟶ Z} {g : Y ⟶ Z}, HasPullback f g := (PB.isPullback _ _).hasPullback
  let _ := hasPullbacks_of_hasLimit_cospan (Family A W)
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

theorem injective_of_mono (f : X ⟶ Y) [Mono f] : Function.Injective f := by
  intro x y h
  exact congr_apply ((cancel_mono f).mp (PB.comm f f)) (PB.mk f f x y h)

theorem mono_iff_injective (f : X ⟶ Y) : Mono f ↔ Function.Injective f :=
  ⟨fun h => @injective_of_mono _ _ _ _ _ f h, mono_of_injective f⟩

end Silmaril.SSA.HeapSlice
