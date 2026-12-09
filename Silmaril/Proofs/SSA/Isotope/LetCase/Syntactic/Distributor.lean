module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Distributor.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Associator

/-! # Proofs: the native left distributor

Both inverse laws are proved by normalization with pure `letBeta`,
`pairBeta`, `pairEta`, `caseBetaL`/`caseBetaR`, `caseEta`, `bindLetPair` and
`bindLetCase`. No arrow other than structural terms occurs.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.DistributorProofs

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm Pure)
open AssociatorProofs (pair_subst)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Type a concrete structural term by its constructors. -/
local macro "tc" : tactic => `(tactic| repeat (first | exact HasType.bv | exact HasType.unit | apply HasType.pair | apply HasType.let₁ | apply HasType.let₂ | apply HasType.inl | apply HasType.inr | apply HasType.case))

/-! ## Typings with an undetermined summand -/

theorem branchL_hasType {n : Nat} {β : BoundCtx τ n} {X Y Z : τ} :
    HasType Φ Γ₀ (β.snoc (product X Y))
      (.let₂ (.bv 0) (.let₁ (.inl (.bv 0)) (.pair (.bv 2) (.bv 0)))) (product X (coprod Y Z)) :=
  .let₂ .bv (.let₁ (.inl (B := Z) .bv) (.pair (.bv (ι := 2)) .bv))

theorem branchR_hasType {n : Nat} {β : BoundCtx τ n} {X Y Z : τ} :
    HasType Φ Γ₀ (β.snoc (product X Z))
      (.let₂ (.bv 0) (.let₁ (.inr (.bv 0)) (.pair (.bv 2) (.bv 0)))) (product X (coprod Y Z)) :=
  .let₂ .bv (.let₁ (.inr (A := Y) .bv) (.pair (.bv (ι := 2)) .bv))

theorem rebuildL_hasType {n : Nat} {β : BoundCtx τ n} {X Y Z : τ} :
    HasType Φ Γ₀ ((β.snoc X).snoc Y) (.let₁ (.inl (.bv 0)) (.pair (.bv 2) (.bv 0)))
      (product X (coprod Y Z)) :=
  .let₁ (.inl (B := Z) .bv) (.pair (.bv (ι := 2)) .bv)

theorem rebuildR_hasType {n : Nat} {β : BoundCtx τ n} {X Y Z : τ} :
    HasType Φ Γ₀ ((β.snoc X).snoc Z) (.let₁ (.inr (.bv 0)) (.pair (.bv 2) (.bv 0)))
      (product X (coprod Y Z)) :=
  .let₁ (.inr (A := Y) .bv) (.pair (.bv (ι := 2)) .bv)

theorem distInvBody_hasType {n : Nat} {β : BoundCtx τ n} {X Y Z : τ} :
    HasType Φ Γ₀ ((β.snoc X).snoc (coprod Y Z))
      (.case (.bv 0) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0))))
      (coprod (product X Y) (product X Z)) :=
  .case .bv (.inl (.pair (.bv (ι := 2)) .bv)) (.inr (.pair (.bv (ι := 2)) .bv))

/-! ## Injections commute with destructuring -/

theorem let₂_inl {A B Q : τ} :
    Eqv pe Γ₀ (.snoc .nil (product A B)) (.let₂ (.bv 0) (.inl (.pair (.bv 1) (.bv 0))) : Tm Empty Φ 1)
      (.inl (.bv 0)) (coprod (product A B) Q) := by
  let P := product A B
  have m1 : Eqv pe Γ₀ (.snoc .nil P) (.let₁ (.bv 0) (.inl (.bv 0)) : Tm Empty Φ 1) (.inl (.bv 0))
      (coprod P Q) :=
    .ax (.structural (.letBeta .bv)) (by tc) (by tc)
  have m2 : Eqv pe Γ₀ (.snoc .nil P)
      (.let₁ (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0))) (.inl (.bv 0)) : Tm Empty Φ 1)
      (.let₁ (.bv 0) (.inl (.bv 0))) (coprod P Q) :=
    .let₁ (.ax (.structural (.pairEta _)) (by tc) .bv) (.refl (by tc))
  have m3 : Eqv pe Γ₀ (.snoc .nil P)
      (.let₁ (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0))) (.inl (.bv 0)) : Tm Empty Φ 1)
      (.let₂ (.bv 0) (.let₁ (.pair (.bv 1) (.bv 0)) (.inl (.bv 0)))) (coprod P Q) :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have m4 : Eqv pe Γ₀ (((BoundCtx.nil.snoc P).snoc A).snoc B)
      (.let₁ (.pair (.bv 1) (.bv 0)) (.inl (.bv 0)) : Tm Empty Φ 3)
      (.inl (.pair (.bv 1) (.bv 0))) (coprod P Q) :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (by tc) (by tc)
  exact (LocallyNameless.Equiv.let₂ (.refl .bv) m4).symm.trans (m3.symm.trans (m2.trans m1))

theorem let₂_inr {A B Q : τ} :
    Eqv pe Γ₀ (.snoc .nil (product A B)) (.let₂ (.bv 0) (.inr (.pair (.bv 1) (.bv 0))) : Tm Empty Φ 1)
      (.inr (.bv 0)) (coprod Q (product A B)) := by
  let P := product A B
  have m1 : Eqv pe Γ₀ (.snoc .nil P) (.let₁ (.bv 0) (.inr (.bv 0)) : Tm Empty Φ 1) (.inr (.bv 0))
      (coprod Q P) :=
    .ax (.structural (.letBeta .bv)) (by tc) (by tc)
  have m2 : Eqv pe Γ₀ (.snoc .nil P)
      (.let₁ (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0))) (.inr (.bv 0)) : Tm Empty Φ 1)
      (.let₁ (.bv 0) (.inr (.bv 0))) (coprod Q P) :=
    .let₁ (.ax (.structural (.pairEta _)) (by tc) .bv) (.refl (by tc))
  have m3 : Eqv pe Γ₀ (.snoc .nil P)
      (.let₁ (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0))) (.inr (.bv 0)) : Tm Empty Φ 1)
      (.let₂ (.bv 0) (.let₁ (.pair (.bv 1) (.bv 0)) (.inr (.bv 0)))) (coprod Q P) :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have m4 : Eqv pe Γ₀ (((BoundCtx.nil.snoc P).snoc A).snoc B)
      (.let₁ (.pair (.bv 1) (.bv 0)) (.inr (.bv 0)) : Tm Empty Φ 3)
      (.inr (.pair (.bv 1) (.bv 0))) (coprod Q P) :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (by tc) (by tc)
  exact (LocallyNameless.Equiv.let₂ (.refl .bv) m4).symm.trans (m3.symm.trans (m2.trans m1))

/-! ## `δ ≫ δ⁻¹ = 𝟙`, one injection at a time -/

/-- `X ◁ inl ≫ δ⁻¹ = inl`. -/
theorem whiskerInl_distInv {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X Y))
      (.let₁ (leftTm (.inl (.bv 0))) (Tm.underBinder (distInvTm (Φ := Φ))))
      (.inl (.bv 0)) (coprod (product X Y) (product X Z)) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := coprod (product X Y) (product X Z)
  let Γ3 := ((BoundCtx.nil.snoc (product X Y)).snoc X).snoc Y
  have l1 := WhiskerProofs.after_destructuring pe (HasType.bv (β := .snoc .nil (product X Y)) (ι := 0))
    (leftBody_hasType (Z := X) (HasType.inl (B := Z) (HasType.bv (β := .snoc .nil Y) (ι := 0))))
    (distInvTm_hasType (Φ := Φ))
  have hP : HasType Φ Γ₀ Γ3 (.pair (.bv 1) (.inl (.bv 0))) (product X (coprod Y Z)) :=
    .pair (.bv (ι := 1)) (.inl .bv)
  have l2 : Eqv pe Γ₀ Γ3 (leftBody (.inl (.bv 0)) : Tm Empty Φ 3) (.pair (.bv 1) (.inl (.bv 0)))
      (product X (coprod Y Z)) :=
    .ax (.structural (.letBeta (.inl .bv))) rebuildL_hasType hP
  have l3 : Eqv pe Γ₀ Γ3 (.let₁ (.pair (.bv 1) (.inl (.bv 0))) (onNewest (distInvTm (Φ := Φ))))
      (.let₂ (.pair (.bv 1) (.inl (.bv 0)))
        (.case (.bv 0) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0))))) T :=
    .ax (.structural (.letBeta (.pair .bv (.inl .bv))))
      (.let₁ hP (onNewest_hasType distInvTm_hasType)) (.let₂ hP distInvBody_hasType)
  have l4 : Eqv pe Γ₀ Γ3
      (.let₂ (.pair (.bv 1) (.inl (.bv 0)))
        (.case (.bv 0) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0)))) : Tm Empty Φ 3)
      (.case (.inl (.bv 0)) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0)))) T :=
    pair_subst pe (A := X) (B := coprod Y Z) (by tc) (by tc) (by tc) .bv (.inl .bv)
  have l5 : Eqv pe Γ₀ Γ3
      (.case (.inl (.bv 0)) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0))) : Tm Empty Φ 3)
      (.let₁ (.bv 0) (.inl (.pair (.bv 2) (.bv 0)))) T :=
    .ax (.structural (.caseBetaL _ _ _))
      (.case (.inl (B := Z) .bv) (.inl (.pair (.bv (ι := 2)) .bv)) (.inr (.pair (.bv (ι := 2)) .bv)))
      (.let₁ .bv (.inl (.pair (.bv (ι := 2)) .bv)))
  have l6 : Eqv pe Γ₀ Γ3 (.let₁ (.bv 0) (.inl (.pair (.bv 2) (.bv 0))) : Tm Empty Φ 3)
      (.inl (.pair (.bv 1) (.bv 0))) T :=
    .ax (.structural (.letBeta .bv)) (by tc) (by tc)
  exact l1.trans ((LocallyNameless.Equiv.let₂ (.refl .bv)
    ((LocallyNameless.Equiv.let₁ l2 (.refl (onNewest_hasType distInvTm_hasType))).trans
      (l3.trans (l4.trans (l5.trans l6))))).trans (let₂_inl pe))

/-- `X ◁ inr ≫ δ⁻¹ = inr`. -/
theorem whiskerInr_distInv {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X Z))
      (.let₁ (leftTm (.inr (.bv 0))) (Tm.underBinder (distInvTm (Φ := Φ))))
      (.inr (.bv 0)) (coprod (product X Y) (product X Z)) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := coprod (product X Y) (product X Z)
  let Γ3 := ((BoundCtx.nil.snoc (product X Z)).snoc X).snoc Z
  have l1 := WhiskerProofs.after_destructuring pe (HasType.bv (β := .snoc .nil (product X Z)) (ι := 0))
    (leftBody_hasType (Z := X) (HasType.inr (A := Y) (HasType.bv (β := .snoc .nil Z) (ι := 0))))
    (distInvTm_hasType (Φ := Φ))
  have hP : HasType Φ Γ₀ Γ3 (.pair (.bv 1) (.inr (.bv 0))) (product X (coprod Y Z)) :=
    .pair (.bv (ι := 1)) (.inr .bv)
  have l2 : Eqv pe Γ₀ Γ3 (leftBody (.inr (.bv 0)) : Tm Empty Φ 3) (.pair (.bv 1) (.inr (.bv 0)))
      (product X (coprod Y Z)) :=
    .ax (.structural (.letBeta (.inr .bv))) rebuildR_hasType hP
  have l3 : Eqv pe Γ₀ Γ3 (.let₁ (.pair (.bv 1) (.inr (.bv 0))) (onNewest (distInvTm (Φ := Φ))))
      (.let₂ (.pair (.bv 1) (.inr (.bv 0)))
        (.case (.bv 0) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0))))) T :=
    .ax (.structural (.letBeta (.pair .bv (.inr .bv))))
      (.let₁ hP (onNewest_hasType distInvTm_hasType)) (.let₂ hP distInvBody_hasType)
  have l4 : Eqv pe Γ₀ Γ3
      (.let₂ (.pair (.bv 1) (.inr (.bv 0)))
        (.case (.bv 0) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0)))) : Tm Empty Φ 3)
      (.case (.inr (.bv 0)) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0)))) T :=
    pair_subst pe (A := X) (B := coprod Y Z) (by tc) (by tc) (by tc) .bv (.inr .bv)
  have l5 : Eqv pe Γ₀ Γ3
      (.case (.inr (.bv 0)) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0))) : Tm Empty Φ 3)
      (.let₁ (.bv 0) (.inr (.pair (.bv 2) (.bv 0)))) T :=
    .ax (.structural (.caseBetaR _ _ _))
      (.case (.inr (A := Y) .bv) (.inl (.pair (.bv (ι := 2)) .bv)) (.inr (.pair (.bv (ι := 2)) .bv)))
      (.let₁ .bv (.inr (.pair (.bv (ι := 2)) .bv)))
  have l6 : Eqv pe Γ₀ Γ3 (.let₁ (.bv 0) (.inr (.pair (.bv 2) (.bv 0))) : Tm Empty Φ 3)
      (.inr (.pair (.bv 1) (.bv 0))) T :=
    .ax (.structural (.letBeta .bv)) (by tc) (by tc)
  exact l1.trans ((LocallyNameless.Equiv.let₂ (.refl .bv)
    ((LocallyNameless.Equiv.let₁ l2 (.refl (onNewest_hasType distInvTm_hasType))).trans
      (l3.trans (l4.trans (l5.trans l6))))).trans (let₂_inr pe))

/-! ## `δ⁻¹ ≫ δ = 𝟙` -/

/-- Re-pairing a fixed component across a case on the other is the pair. -/
theorem case_pair {X Y Z : τ} :
    Eqv pe Γ₀ (((BoundCtx.nil.snoc (product X (coprod Y Z))).snoc X).snoc (coprod Y Z))
      (.case (.bv 0) (.pair (.bv 2) (.inl (.bv 0))) (.pair (.bv 2) (.inr (.bv 0))) : Tm Empty Φ 3)
      (.pair (.bv 1) (.bv 0)) (product X (coprod Y Z)) := by
  let T := product X (coprod Y Z)
  let Γ3 := ((BoundCtx.nil.snoc (product X (coprod Y Z))).snoc X).snoc (coprod Y Z)
  have e1 : Eqv pe Γ₀ Γ3 (.let₁ (.bv 0) (.pair (.bv 2) (.bv 0)) : Tm Empty Φ 3)
      (.pair (.bv 1) (.bv 0)) T :=
    .ax (.structural (.letBeta .bv)) (by tc) (by tc)
  have hη : HasType Φ Γ₀ Γ3 (.case (.bv 0) (.inl (.bv 0)) (.inr (.bv 0))) (coprod Y Z) :=
    .case .bv (.inl .bv) (.inr .bv)
  have hk : HasType Φ Γ₀ (Γ3.snoc (coprod Y Z)) (.pair (.bv 2) (.bv 0)) T :=
    .pair (.bv (ι := 2)) .bv
  have hl : HasType Φ Γ₀ (Γ3.snoc Y) (.let₁ (.inl (.bv 0)) (.pair (.bv 3) (.bv 0))) T :=
    .let₁ (.inl (B := Z) .bv) (.pair (.bv (ι := 3)) .bv)
  have hr : HasType Φ Γ₀ (Γ3.snoc Z) (.let₁ (.inr (.bv 0)) (.pair (.bv 3) (.bv 0))) T :=
    .let₁ (.inr (A := Y) .bv) (.pair (.bv (ι := 3)) .bv)
  have e2 : Eqv pe Γ₀ Γ3
      (.let₁ (.case (.bv 0) (.inl (.bv 0)) (.inr (.bv 0))) (.pair (.bv 2) (.bv 0)) : Tm Empty Φ 3)
      (.let₁ (.bv 0) (.pair (.bv 2) (.bv 0))) T :=
    .let₁ (.ax (.structural (.caseEta _)) hη .bv) (.refl hk)
  have e3 : Eqv pe Γ₀ Γ3
      (.let₁ (.case (.bv 0) (.inl (.bv 0)) (.inr (.bv 0))) (.pair (.bv 2) (.bv 0)) : Tm Empty Φ 3)
      (.case (.bv 0) (.let₁ (.inl (.bv 0)) (.pair (.bv 3) (.bv 0)))
        (.let₁ (.inr (.bv 0)) (.pair (.bv 3) (.bv 0)))) T :=
    .ax (.sequencing (.bindLetCase _ _ _ _)) (.let₁ hη hk) (.case .bv hl hr)
  have el : Eqv pe Γ₀ (Γ3.snoc Y) (.let₁ (.inl (.bv 0)) (.pair (.bv 3) (.bv 0)) : Tm Empty Φ 4)
      (.pair (.bv 2) (.inl (.bv 0))) T :=
    .ax (.structural (.letBeta (.inl .bv))) hl (.pair (.bv (ι := 2)) (.inl .bv))
  have er : Eqv pe Γ₀ (Γ3.snoc Z) (.let₁ (.inr (.bv 0)) (.pair (.bv 3) (.bv 0)) : Tm Empty Φ 4)
      (.pair (.bv 2) (.inr (.bv 0))) T :=
    .ax (.structural (.letBeta (.inr .bv))) hr (.pair (.bv (ι := 2)) (.inr .bv))
  exact (LocallyNameless.Equiv.case (.refl .bv) el er).symm.trans (e3.symm.trans (e2.trans e1))

theorem distInv_dist {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X (coprod Y Z)))
      (.let₁ (distInvTm (Φ := Φ)) (Tm.underBinder distTm)) (.bv 0) (product X (coprod Y Z)) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := product X (coprod Y Z)
  let S := coprod (product X Y) (product X Z)
  let Γ1 := BoundCtx.nil.snoc (product X (coprod Y Z))
  let Γ3 := (Γ1.snoc X).snoc (coprod Y Z)
  have hD : HasType Φ Γ₀ (.snoc .nil S) distTm T := distTm_hasType
  have hB : HasType Φ Γ₀ Γ3
      (.case (.bv 0) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0)))) S :=
    distInvBody_hasType
  have b1 : Eqv pe Γ₀ Γ1 (.let₁ (distInvTm (Φ := Φ)) (onNewest distTm))
      (.let₂ (.bv 0) (.let₁ (.case (.bv 0) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0))))
        (onNewest distTm))) T :=
    WhiskerProofs.after_destructuring pe .bv hB hD
  have hl : HasType Φ Γ₀ (Γ3.snoc Y) (.inl (.pair (.bv 2) (.bv 0))) S :=
    .inl (.pair (.bv (ι := 2)) .bv)
  have hr : HasType Φ Γ₀ (Γ3.snoc Z) (.inr (.pair (.bv 2) (.bv 0))) S :=
    .inr (.pair (.bv (ι := 2)) .bv)
  have b2 : Eqv pe Γ₀ Γ3
      (.let₁ (.case (.bv 0) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0))))
        (onNewest (distTm (Φ := Φ))))
      (.case (.bv 0) (.let₁ (.inl (.pair (.bv 2) (.bv 0))) (onNewest distTm))
        (.let₁ (.inr (.pair (.bv 2) (.bv 0))) (onNewest distTm))) T := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLetCase _ _ _ _))
      (.let₁ hB (onNewest_hasType hD))
      (.case .bv (.let₁ hl (HasType.underBinder (onNewest_hasType hD)))
        (.let₁ hr (HasType.underBinder (onNewest_hasType hD))))
    rwa [WhiskerProofs.underBinder_onNewest] at e
  have hcase : ∀ {W : τ} {e : Tm Empty Φ 4}, HasType Φ Γ₀ (Γ3.snoc W) e S →
      HasType Φ Γ₀ (Γ3.snoc W) (.case e
        (.let₂ (.bv 0) (.let₁ (.inl (.bv 0)) (.pair (.bv 2) (.bv 0))))
        (.let₂ (.bv 0) (.let₁ (.inr (.bv 0)) (.pair (.bv 2) (.bv 0))))) T :=
    fun he => .case he branchL_hasType branchR_hasType
  -- left branch
  have bl1 : Eqv pe Γ₀ (Γ3.snoc Y) (.let₁ (.inl (.pair (.bv 2) (.bv 0))) (onNewest (distTm (Φ := Φ))))
      (.case (.inl (.pair (.bv 2) (.bv 0)))
        (.let₂ (.bv 0) (.let₁ (.inl (.bv 0)) (.pair (.bv 2) (.bv 0))))
        (.let₂ (.bv 0) (.let₁ (.inr (.bv 0)) (.pair (.bv 2) (.bv 0))))) T :=
    .ax (.structural (.letBeta (.inl (.pair .bv .bv))))
      (.let₁ hl (onNewest_hasType hD)) (hcase hl)
  have bl2 : Eqv pe Γ₀ (Γ3.snoc Y)
      (.case (.inl (.pair (.bv 2) (.bv 0)))
        (.let₂ (.bv 0) (.let₁ (.inl (.bv 0)) (.pair (.bv 2) (.bv 0))))
        (.let₂ (.bv 0) (.let₁ (.inr (.bv 0)) (.pair (.bv 2) (.bv 0)))) : Tm Empty Φ 4)
      (.let₁ (.pair (.bv 2) (.bv 0)) (.let₂ (.bv 0) (.let₁ (.inl (.bv 0)) (.pair (.bv 2) (.bv 0))))) T :=
    .ax (.structural (.caseBetaL _ _ _)) (hcase hl)
      (.let₁ (.pair (.bv (ι := 2)) .bv) branchL_hasType)
  have bl3 : Eqv pe Γ₀ (Γ3.snoc Y)
      (.let₁ (.pair (.bv 2) (.bv 0)) (.let₂ (.bv 0) (.let₁ (.inl (.bv 0)) (.pair (.bv 2) (.bv 0))))
        : Tm Empty Φ 4)
      (.let₂ (.pair (.bv 2) (.bv 0)) (.let₁ (.inl (.bv 0)) (.pair (.bv 2) (.bv 0)))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (.pair (.bv (ι := 2)) .bv) branchL_hasType)
      (.let₂ (.pair (.bv (ι := 2)) .bv) rebuildL_hasType)
  have bl4 : Eqv pe Γ₀ (Γ3.snoc Y)
      (.let₂ (.pair (.bv 2) (.bv 0)) (.let₁ (.inl (.bv 0)) (.pair (.bv 2) (.bv 0))) : Tm Empty Φ 4)
      (.let₁ (.inl (.bv 0)) (.pair (.bv 3) (.bv 0))) T :=
    pair_subst pe (A := X) (B := Y) (.bv (ι := 2)) .bv rebuildL_hasType .bv .bv
  have bl5 : Eqv pe Γ₀ (Γ3.snoc Y) (.let₁ (.inl (.bv 0)) (.pair (.bv 3) (.bv 0)) : Tm Empty Φ 4)
      (.pair (.bv 2) (.inl (.bv 0))) T :=
    .ax (.structural (.letBeta (.inl .bv))) (.let₁ (.inl (B := Z) .bv) (.pair (.bv (ι := 3)) .bv))
      (.pair (.bv (ι := 2)) (.inl .bv))
  -- right branch
  have br1 : Eqv pe Γ₀ (Γ3.snoc Z) (.let₁ (.inr (.pair (.bv 2) (.bv 0))) (onNewest (distTm (Φ := Φ))))
      (.case (.inr (.pair (.bv 2) (.bv 0)))
        (.let₂ (.bv 0) (.let₁ (.inl (.bv 0)) (.pair (.bv 2) (.bv 0))))
        (.let₂ (.bv 0) (.let₁ (.inr (.bv 0)) (.pair (.bv 2) (.bv 0))))) T :=
    .ax (.structural (.letBeta (.inr (.pair .bv .bv))))
      (.let₁ hr (onNewest_hasType hD)) (hcase hr)
  have br2 : Eqv pe Γ₀ (Γ3.snoc Z)
      (.case (.inr (.pair (.bv 2) (.bv 0)))
        (.let₂ (.bv 0) (.let₁ (.inl (.bv 0)) (.pair (.bv 2) (.bv 0))))
        (.let₂ (.bv 0) (.let₁ (.inr (.bv 0)) (.pair (.bv 2) (.bv 0)))) : Tm Empty Φ 4)
      (.let₁ (.pair (.bv 2) (.bv 0)) (.let₂ (.bv 0) (.let₁ (.inr (.bv 0)) (.pair (.bv 2) (.bv 0))))) T :=
    .ax (.structural (.caseBetaR _ _ _)) (hcase hr)
      (.let₁ (.pair (.bv (ι := 2)) .bv) branchR_hasType)
  have br3 : Eqv pe Γ₀ (Γ3.snoc Z)
      (.let₁ (.pair (.bv 2) (.bv 0)) (.let₂ (.bv 0) (.let₁ (.inr (.bv 0)) (.pair (.bv 2) (.bv 0))))
        : Tm Empty Φ 4)
      (.let₂ (.pair (.bv 2) (.bv 0)) (.let₁ (.inr (.bv 0)) (.pair (.bv 2) (.bv 0)))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (.pair (.bv (ι := 2)) .bv) branchR_hasType)
      (.let₂ (.pair (.bv (ι := 2)) .bv) rebuildR_hasType)
  have br4 : Eqv pe Γ₀ (Γ3.snoc Z)
      (.let₂ (.pair (.bv 2) (.bv 0)) (.let₁ (.inr (.bv 0)) (.pair (.bv 2) (.bv 0))) : Tm Empty Φ 4)
      (.let₁ (.inr (.bv 0)) (.pair (.bv 3) (.bv 0))) T :=
    pair_subst pe (A := X) (B := Z) (.bv (ι := 2)) .bv rebuildR_hasType .bv .bv
  have br5 : Eqv pe Γ₀ (Γ3.snoc Z) (.let₁ (.inr (.bv 0)) (.pair (.bv 3) (.bv 0)) : Tm Empty Φ 4)
      (.pair (.bv 2) (.inr (.bv 0))) T :=
    .ax (.structural (.letBeta (.inr .bv))) (.let₁ (.inr (A := Y) .bv) (.pair (.bv (ι := 3)) .bv))
      (.pair (.bv (ι := 2)) (.inr .bv))
  have b3 := LocallyNameless.Equiv.case (.refl (.bv (β := Γ3) (ι := 0)))
    (bl1.trans (bl2.trans (bl3.trans (bl4.trans bl5))))
    (br1.trans (br2.trans (br3.trans (br4.trans br5))))
  have b5 : Eqv pe Γ₀ Γ1 (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0)) : Tm Empty Φ 1) (.bv 0) T :=
    .ax (.structural (.pairEta _)) (.let₂ .bv (.pair (.bv (ι := 1)) .bv)) .bv
  exact b1.trans ((LocallyNameless.Equiv.let₂ (.refl .bv)
    (b2.trans (b3.trans (case_pair pe)))).trans b5)

end Silmaril.Isotope.LetCase.Syntactic.DistributorProofs
