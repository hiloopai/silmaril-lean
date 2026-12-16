module

public import Silmaril.SSA.HeapSlice.Tensor

/-!
# Nominal function space

Neel Krishnaswami, *ssa-v2*, `notes/heap-monad.md` §2.3.
The graph of the partial operation specifies both the domain and the
required output footprint. No value is required outside that domain.
-/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

namespace Split

variable {A W : Type} [Nominal A W] (R : Split A W) (X Y : Family A W)

/-- A function with a specified footprint, before imposing finite support. -/
structure Arrow where
  fp : W
  app (x : X) {w : W} (h : R.rel fp (X.fp x) w) : Y
  out (x : X) {w : W} (h : R.rel fp (X.fp x) w) : Y.fp (app x h) = w

variable {R X Y}

namespace Arrow

theorem ext {f g : R.Arrow X Y} (e : f.fp = g.fp)
    (h : ∀ x w (p : R.rel f.fp (X.fp x) w) (q : R.rel g.fp (X.fp x) w),
      f.app x p = g.app x q) : f = g := by
  cases f; cases g; cases e
  congr 1; funext x w p; exact h x w p p

theorem app_congr (f : R.Arrow X Y) {x y : X} {v w : W}
    (p : R.rel f.fp (X.fp x) v) (q : R.rel f.fp (X.fp y) w) (h : x = y) :
    f.app x p = f.app y q := by
  subst y; cases R.unique p q; rfl

theorem rename_inv (π : FinPerm A) {h w : W} {x : X}
    (p : R.rel (π • h) (X.fp x) w) : R.rel h (X.fp (π⁻¹ • x)) (π⁻¹ • w) := by
  simpa using R.rename π⁻¹ p

/-- Transport the domain contravariantly and the result covariantly. -/
instance : SMul (FinPerm A) (R.Arrow X Y) where
  smul π f := {
    fp := π • f.fp
    app x _ p := π • f.app (π⁻¹ • x) (rename_inv π p)
    out x _ p := by rw [Y.fp_smul, f.out, smul_inv_smul] }

@[simp] theorem smul_fp (π : FinPerm A) (f : R.Arrow X Y) :
    (π • f).fp = π • f.fp := rfl

theorem smul_app (π : FinPerm A) (f : R.Arrow X Y) (x : X) {w : W}
    (h : R.rel (π • f).fp (X.fp x) w) :
    (π • f).app x h = π • f.app (π⁻¹ • x) (rename_inv π h) := rfl

instance : MulAction (FinPerm A) (R.Arrow X Y) where
  one_smul f := ext (one_smul _ _) (by
    intro x w p q
    rw [smul_app, one_smul]; exact app_congr _ _ _ (by simp))
  mul_smul π σ f := ext (mul_smul π σ _) (by
    intro x w p q
    rw [smul_app, smul_app, smul_app, ← mul_smul]
    exact congrArg ((π * σ) • ·) (app_congr _ _ _ (by simp [mul_smul])))

end Arrow

variable (R X Y)

/-- The finitely supported pairs of a footprint and a compatible function. -/
def Wand := {f : R.Arrow X Y // ∃ s : Finset A, Supports (s : Set A) f}

variable {R X Y}

instance : Nominal A (R.Wand X Y) where
  smul π f := ⟨π • f.val, by
    classical
    obtain ⟨s, h⟩ := f.property
    exact ⟨s.image π, by simpa using h.smul π⟩⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul π σ _ := Subtype.ext (mul_smul π σ _)
  exists_supports f := by
    obtain ⟨s, h⟩ := f.property
    exact ⟨s, fun π e => Subtype.ext (h π e)⟩

variable (R X Y)

@[implicit_reducible] def wand : Family A W where
  carrier := R.Wand X Y
  fp f := f.val.fp
  fp_smul _ _ := rfl

end Split

variable {A W : Type} [NomSepAlg A W]

abbrev wand (X Y : Family A W) := (separation A W).wand X Y

end Silmaril.SSA.HeapSlice
