module

public import Silmaril.SSA.HeapSlice.Functions

/-! # Evaluation and currying for Neel Krishnaswami's heap tensor (§2.4) -/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

namespace Split

variable {A W : Type} [Nominal A W] (R : Split A W) (X Y : Family A W)

/-- Evaluation on a compatible input. -/
def ev : Hom (R.tensor (R.wand X Y) X) Y where
  toFun p := p.fst.val.app p.snd p.join
  map_smul π p := by
    change (π • p.fst.val).app (π • p.snd) _ = _
    erw [Arrow.smul_app]
    exact congrArg (π • ·) (Arrow.app_congr _ _ _ (inv_smul_smul _ _))
  map_fp p := p.fst.val.out _ _

variable {X Y} {Z : Family A W}

/-- A section at a fixed parameter, before packaging its support. -/
def sectionAt (f : Hom (R.tensor Z X) Y) (z : Z) : R.Arrow X Y where
  fp := Z.fp z
  app x w h := f ⟨z, x, w, h⟩
  out x w h := f.map_fp ⟨z, x, w, h⟩

theorem sectionAt_smul (f : Hom (R.tensor Z X) Y) (π : FinPerm A) (z : Z) :
    R.sectionAt f (π • z) = π • R.sectionAt f z := by
  apply Arrow.ext (Z.fp_smul π z); intro x w p q
  rw [Arrow.smul_app]; unfold sectionAt; dsimp only; rw [← f.map_smul]
  exact congrArg f (Pair.ext rfl (smul_inv_smul _ _).symm)

/-- Any set supporting the parameter supports the curried section. -/
theorem supports_sectionAt (f : Hom (R.tensor Z X) Y) {s : Set A} {z : Z} (h : Supports s z) :
    Supports s (R.sectionAt f z) := by
  intro π e
  rw [← R.sectionAt_smul, h π e]

def curry (f : Hom (R.tensor Z X) Y) : Hom Z (R.wand X Y) where
  toFun z := ⟨R.sectionAt f z, by
    obtain ⟨s, h⟩ := Nominal.exists_supports (𝔸 := A) z
    exact ⟨s, R.supports_sectionAt f h⟩⟩
  map_smul π z := Subtype.ext (R.sectionAt_smul f π z)
  map_fp _ := rfl

def uncurry (g : Hom Z (R.wand X Y)) : Hom (R.tensor Z X) Y :=
  (R.map g (Hom.id X)).comp (R.ev X Y)

@[simp] theorem uncurry_curry (f : Hom (R.tensor Z X) Y) : R.uncurry (R.curry f) = f := rfl

@[simp] theorem curry_uncurry (g : Hom Z (R.wand X Y)) : R.curry (R.uncurry g) = g :=
  Hom.ext fun z => Subtype.ext (Arrow.ext (g.map_fp z).symm (fun _ _ _ _ => rfl))

theorem curry_natural {Z' : Family A W} (k : Hom Z' Z) (f : Hom (R.tensor Z X) Y) :
    R.curry ((R.map k (Hom.id X)).comp f) = k.comp (R.curry f) :=
  Hom.ext fun z => Subtype.ext (Arrow.ext (k.map_fp z).symm (fun _ _ _ _ => rfl))

/-- Natural bijection for the right tensor. -/
def homEquiv (X Z Y : Family A W) : (R.tensor Z X ⟶ Y) ≃ (Z ⟶ R.wand X Y) where
  toFun := R.curry
  invFun := R.uncurry
  left_inv := R.uncurry_curry
  right_inv := R.curry_uncurry

end Split

variable {A W : Type} [NomSepAlg A W]
abbrev ev (X Y : Family A W) := (separation A W).ev X Y

variable {X Y Z : Family A W}
abbrev curry (f : Hom (tensor Z X) Y) := (separation A W).curry f
abbrev uncurry (f : Hom Z (wand X Y)) := (separation A W).uncurry f

end Silmaril.SSA.HeapSlice
