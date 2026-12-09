module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Distributor.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Premonoidal.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Coproducts.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Distributor

/-! # The native left distributor in the LetCase syntactic category

On the native LetCase syntactic category (one-variable terms modulo repaired
`AbortEquiv`), LetCase syntax only:

- `nativeDistributor X Y Z : (X ⊗ Y) + (X ⊗ Z) ≅ X ⊗ (Y + Z)` on the native
  coproduct. The hom is the copairing of the whiskered injections
  `X ◁ inl` and `X ◁ inr`. The inverse is the pure term
  `let₂ x (case x₀ (inl (pair x₂ x₀)) (inr (pair x₂ x₀)))`, by case and
  pairing. The inverse laws use `letBeta`, `pairBeta`, `pairEta`,
  `caseBetaL`/`caseBetaR`, `caseEta`, `bindLetPair` and `bindLetCase`.
- `leftHom_eq`: the canonical left distributor
  `DistributiveTensor.leftHom`, built from Mathlib's chosen coproducts, is
  `nativeDistributor` conjugated by the comparisons with the chosen
  coproducts.
- `distributiveTensor`, `distributivePremonoidalCategory`: the checked
  instances required by the direct distributive Freyd model.

The `DistributivePremonoidalCategory` interface asks only for the binary left
distributor to be invertible. It has no nullary obligation (`X ⊗ 0 ≅ 0`). The
initial object it needs through `HasFiniteCoproducts` is the native `empty`
(`isInitial`). Preservation of finite coproducts, including the initial object,
is a field of `DistributiveFreydCategory` on the Freyd functor, which is
separate work.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory CategoryTheory.Limits CategoryTheory.PremonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless (Refinement Tm)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)
local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

theorem whiskerInl_distInv {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X Y))
      (.let₁ (leftTm (.inl (.bv 0))) (Tm.underBinder (distInvTm (Φ := Φ))))
      (.inl (.bv 0)) (coprod (product X Y) (product X Z)) :=
  DistributorProofs.whiskerInl_distInv pe

theorem whiskerInr_distInv {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X Z))
      (.let₁ (leftTm (.inr (.bv 0))) (Tm.underBinder (distInvTm (Φ := Φ))))
      (.inr (.bv 0)) (coprod (product X Y) (product X Z)) :=
  DistributorProofs.whiskerInr_distInv pe

theorem distInv_dist {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X (coprod Y Z)))
      (.let₁ (distInvTm (Φ := Φ)) (Tm.underBinder distTm)) (.bv 0) (product X (coprod Y Z)) :=
  DistributorProofs.distInv_dist pe

/-- `(X ⊗ Y) + (X ⊗ Z) ≅ X ⊗ (Y + Z)` on the native coproduct. -/
@[expose] def nativeDistributor (X Y Z : Obj τ Φ pe) :
    coprodObj pe (X ⊗ Y) (X ⊗ Z) ≅ X ⊗ coprodObj pe Y Z where
  hom := descHom pe (X ◁ inlHom pe Y Z) (X ◁ inrHom pe Y Z)
  inv := Quotient.mk _ ⟨distInvTm, distInvTm_hasType⟩
  hom_inv_id := by
    rw [descHom_comp]
    have hl : X ◁ inlHom pe Y Z ≫ (Quotient.mk _ ⟨distInvTm, distInvTm_hasType⟩ :
        X ⊗ coprodObj pe Y Z ⟶ coprodObj pe (X ⊗ Y) (X ⊗ Z)) = inlHom pe _ _ :=
      Quotient.sound (Refinement.equiv (whiskerInl_distInv pe))
    have hr : X ◁ inrHom pe Y Z ≫ (Quotient.mk _ ⟨distInvTm, distInvTm_hasType⟩ :
        X ⊗ coprodObj pe Y Z ⟶ coprodObj pe (X ⊗ Y) (X ⊗ Z)) = inrHom pe _ _ :=
      Quotient.sound (Refinement.equiv (whiskerInr_distInv pe))
    rw [hl, hr]
    exact descHom_inl_inr pe _ _
  inv_hom_id := Quotient.sound (Refinement.equiv (distInv_dist pe))

theorem coprodIso_inv_eq (X Y : Obj τ Φ pe) :
    (coprodIso pe X Y).inv = coprod.desc (inlHom pe X Y) (inrHom pe X Y) := by
  rw [coprod_desc_eq, descHom_inl_inr, Category.comp_id]

theorem inlHom_coprodIso_hom (X Y : Obj τ Φ pe) :
    inlHom pe X Y ≫ (coprodIso pe X Y).hom = coprod.inl := by
  rw [← coprod.inl_desc (inlHom pe X Y) (inrHom pe X Y), ← coprodIso_inv_eq, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem inrHom_coprodIso_hom (X Y : Obj τ Φ pe) :
    inrHom pe X Y ≫ (coprodIso pe X Y).hom = coprod.inr := by
  rw [← coprod.inr_desc (inlHom pe X Y) (inrHom pe X Y), ← coprodIso_inv_eq, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The canonical left distributor on the chosen coproducts is the native one,
conjugated by the comparisons with the chosen coproducts. -/
theorem leftHom_eq (X Y Z : Obj τ Φ pe) :
    DistributiveTensor.leftHom X Y Z =
      (coprodIso pe (X ⊗ Y) (X ⊗ Z)).inv ≫ (nativeDistributor pe X Y Z).hom ≫
        X ◁ (coprodIso pe Y Z).hom := by
  rw [DistributiveTensor.leftHom, coprod_desc_eq]
  congr 1
  rw [nativeDistributor, descHom_comp, ← PremonoidalCategory.whiskerLeft_comp,
    ← PremonoidalCategory.whiskerLeft_comp, inlHom_coprodIso_hom, inrHom_coprodIso_hom]

/-- **The tensor distributes over the chosen binary coproducts.** -/
instance distributiveTensor : DistributiveTensor (Obj τ Φ pe) where
  left_isIso X Y Z := by
    rw [leftHom_eq]
    exact ((coprodIso pe (X ⊗ Y) (X ⊗ Z)).symm ≪≫ nativeDistributor pe X Y Z ≪≫
      whiskerLeftIso X (coprodIso pe Y Z)).isIso_hom

/-- **The native LetCase syntactic category is distributive premonoidal.** -/
instance distributivePremonoidalCategory : DistributivePremonoidalCategory (Obj τ Φ pe) := {}

end Silmaril.Isotope.LetCase.Syntactic
