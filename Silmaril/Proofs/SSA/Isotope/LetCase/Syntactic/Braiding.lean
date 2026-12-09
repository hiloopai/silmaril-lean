module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Braiding.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Associator

/-! # Proofs: the native braiding

Every equation is proved by normalizing both sides to the same nested
destructuring of the input, using pure `letBeta`, `pairBeta`, `pairEta`,
`bindLet` and `bindLetPair`. In the naturality equations the effectful arrow
runs once on a variable slot on both sides; two arbitrary effects are never
exchanged.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.BraidingProofs

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm Pure)
open AssociatorProofs (pair_subst)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Type a concrete structural term by its constructors. -/
local macro "tc" : tactic => `(tactic| repeat (first | exact HasType.bv | exact HasType.unit | apply HasType.pair | apply HasType.let₁ | apply HasType.let₂))

/-! ## Symmetry -/

/-- `σ ≫ σ = 𝟙`. -/
theorem swap_swap {X Y : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X Y)) (.let₁ (swapTm (Φ := Φ)) (Tm.underBinder swapTm))
      (.bv 0) (product X Y) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let Γ3 := ((BoundCtx.nil.snoc (product X Y)).snoc X).snoc Y
  have s1 : Eqv pe Γ₀ (.snoc .nil (product X Y)) (.let₁ (swapTm (Φ := Φ)) (onNewest swapTm))
      (.let₂ (.bv 0) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest swapTm))) (product X Y) :=
    WhiskerProofs.after_destructuring pe .bv (by tc) swapTm_hasType
  have s2 : Eqv pe Γ₀ Γ3 (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest (swapTm (Φ := Φ))))
      (.let₂ (.pair (.bv 0) (.bv 1)) (.pair (.bv 0) (.bv 1))) (product X Y) :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (by tc) (onNewest_hasType swapTm_hasType))
      (by tc)
  have s3 : Eqv pe Γ₀ Γ3 (.let₂ (.pair (.bv 0) (.bv 1)) (.pair (.bv 0) (.bv 1)) : Tm Empty Φ 3)
      (.pair (.bv 1) (.bv 0)) (product X Y) :=
    pair_subst pe (A := Y) (B := X) (by tc) (by tc) (by tc) .bv .bv
  have s4 : Eqv pe Γ₀ (.snoc .nil (product X Y)) (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0)) : Tm Empty Φ 1)
      (.bv 0) (product X Y) :=
    .ax (.structural (.pairEta _)) (by tc) .bv
  exact s1.trans ((LocallyNameless.Equiv.let₂ (.refl .bv) (s2.trans s3)).trans s4)

/-! ## Naturality -/

/-- `f ▷ Z ≫ σ = σ ≫ Z ◁ f`, at the term level. -/
theorem swap_natural_left {X X' Z : τ} {f : Tm Empty Φ 1} (hf : HasType Φ Γ₀ (.snoc .nil X) f X') :
    Eqv pe Γ₀ (.snoc .nil (product X Z)) (.let₁ (rightTm f) (Tm.underBinder swapTm))
      (.let₁ swapTm (Tm.underBinder (leftTm f))) (product Z X') := by
  rw [WhiskerProofs.underBinder_eq_onNewest, WhiskerProofs.underBinder_eq_onNewest]
  let T := product Z X'
  let Γ3 := ((BoundCtx.nil.snoc (product X Z)).snoc X).snoc Z
  have l1 := WhiskerProofs.after_destructuring pe (HasType.bv (β := .snoc .nil (product X Z)) (ι := 0))
    (rightBody_hasType (Z := Z) hf) swapTm_hasType
  have l2 : Eqv pe Γ₀ Γ3 (.let₁ (rightBody f) (onNewest swapTm))
      (.let₁ (onSecond f) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest swapTm))) T := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (rightBody_hasType (Z := Z) hf) (onNewest_hasType (β := Γ3) swapTm_hasType))
      (.let₁ (onSecond_hasType hf) (.let₁ (.pair .bv (.bv (ι := 1)))
        (HasType.underBinder (onNewest_hasType swapTm_hasType))))
    rwa [WhiskerProofs.underBinder_onNewest] at e
  have l3 : Eqv pe Γ₀ (Γ3.snoc X') (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest (swapTm (Φ := Φ))))
      (.let₂ (.pair (.bv 0) (.bv 1)) (.pair (.bv 0) (.bv 1))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (by tc) (onNewest_hasType swapTm_hasType))
      (by tc)
  have l4 : Eqv pe Γ₀ (Γ3.snoc X') (.let₂ (.pair (.bv 0) (.bv 1)) (.pair (.bv 0) (.bv 1)) : Tm Empty Φ 4)
      (.pair (.bv 1) (.bv 0)) T :=
    pair_subst pe (A := X') (B := Z) (by tc) (by tc) (by tc) .bv .bv
  have lhs := l1.trans (LocallyNameless.Equiv.let₂ (.refl .bv)
    (l2.trans (LocallyNameless.Equiv.let₁ (.refl (onSecond_hasType hf)) (l3.trans l4))))
  have r1 := WhiskerProofs.after_destructuring pe (HasType.bv (β := .snoc .nil (product X Z)) (ι := 0))
    (HasType.pair (β := Γ3) (.bv (ι := 0)) (.bv (ι := 1))) (leftTm_hasType (Z := Z) hf)
  have r2 := WhiskerProofs.let_left_pair pe (Z := Z) hf (HasType.bv (β := Γ3) (ι := 0))
    (.bv (ι := 1)) .bv .bv
  rw [Tm.bsubst_bv_eq_rename (fun _ => 1) f] at r2
  exact lhs.trans (r1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) r2)).symm

/-- `X ◁ f ≫ σ = σ ≫ f ▷ X`, at the term level. -/
theorem swap_natural_right {X Y Y' : τ} {f : Tm Empty Φ 1} (hf : HasType Φ Γ₀ (.snoc .nil Y) f Y') :
    Eqv pe Γ₀ (.snoc .nil (product X Y)) (.let₁ (leftTm f) (Tm.underBinder swapTm))
      (.let₁ swapTm (Tm.underBinder (rightTm f))) (product Y' X) := by
  rw [WhiskerProofs.underBinder_eq_onNewest, WhiskerProofs.underBinder_eq_onNewest]
  let T := product Y' X
  let Γ3 := ((BoundCtx.nil.snoc (product X Y)).snoc X).snoc Y
  have l1 := WhiskerProofs.after_destructuring pe (HasType.bv (β := .snoc .nil (product X Y)) (ι := 0))
    (leftBody_hasType (Z := X) hf) swapTm_hasType
  have l2 : Eqv pe Γ₀ Γ3 (.let₁ (leftBody f) (onNewest swapTm))
      (.let₁ (onNewest f) (.let₁ (.pair (.bv 2) (.bv 0)) (onNewest swapTm))) T := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (leftBody_hasType (Z := X) hf) (onNewest_hasType (β := Γ3) swapTm_hasType))
      (.let₁ (onNewest_hasType hf) (.let₁ (.pair (.bv (ι := 2)) .bv)
        (HasType.underBinder (onNewest_hasType swapTm_hasType))))
    rwa [WhiskerProofs.underBinder_onNewest] at e
  have l3 : Eqv pe Γ₀ (Γ3.snoc Y') (.let₁ (.pair (.bv 2) (.bv 0)) (onNewest (swapTm (Φ := Φ))))
      (.let₂ (.pair (.bv 2) (.bv 0)) (.pair (.bv 0) (.bv 1))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (by tc) (onNewest_hasType swapTm_hasType))
      (by tc)
  have l4 : Eqv pe Γ₀ (Γ3.snoc Y') (.let₂ (.pair (.bv 2) (.bv 0)) (.pair (.bv 0) (.bv 1)) : Tm Empty Φ 4)
      (.pair (.bv 0) (.bv 2)) T :=
    pair_subst pe (A := X) (B := Y') (by tc) (by tc) (by tc) .bv .bv
  have lhs := l1.trans (LocallyNameless.Equiv.let₂ (.refl .bv)
    (l2.trans (LocallyNameless.Equiv.let₁ (.refl (onNewest_hasType hf)) (l3.trans l4))))
  have r1 := WhiskerProofs.after_destructuring pe (HasType.bv (β := .snoc .nil (product X Y)) (ι := 0))
    (HasType.pair (β := Γ3) (.bv (ι := 0)) (.bv (ι := 1))) (rightTm_hasType (Z := X) hf)
  have r2 := WhiskerProofs.let_right_pair pe (Z := X) hf (HasType.bv (β := Γ3) (ι := 0))
    (.bv (ι := 1)) .bv .bv
  rw [Tm.bsubst_bv_eq_rename (fun _ => 0) f] at r2
  exact lhs.trans (r1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) r2)).symm

/-! ## Hexagons

Every map in a hexagon is a closed pure structural term. Each composite tail
is first normalized, then composed with the head.
-/

theorem hexFwdTail_hasType {X Y Z : τ} :
    HasType Φ Γ₀ (.snoc .nil (product X (product Y Z)))
      (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 3)))))
      (product Y (product Z X)) := by tc

theorem hexFwdTail'_hasType {X Y Z : τ} :
    HasType Φ Γ₀ (.snoc .nil (product (product Y X) Z))
      (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 2) (.bv 0)))))
      (product Y (product Z X)) := by tc

theorem hexRevTail_hasType {X Y Z : τ} :
    HasType Φ Γ₀ (.snoc .nil (product (product X Y) Z))
      (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.pair (.bv 2) (.bv 1)) (.bv 0))))
      (product (product Z X) Y) := by tc

theorem hexRevTail'_hasType {X Y Z : τ} :
    HasType Φ Γ₀ (.snoc .nil (product X (product Z Y)))
      (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.pair (.bv 1) (.bv 3)) (.bv 0))))
      (product (product Z X) Y) := by tc

/-- `σ ≫ α` in normal form. -/
theorem hex_fwd_tail {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X (product Y Z)))
      (.let₁ (swapTm (Φ := Φ)) (Tm.underBinder assocTm))
      (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 3)))))
      (product Y (product Z X)) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := product Y (product Z X)
  let Γ3 := ((BoundCtx.nil.snoc (product X (product Y Z))).snoc X).snoc (product Y Z)
  have t1 : Eqv pe Γ₀ (.snoc .nil (product X (product Y Z))) (.let₁ (swapTm (Φ := Φ)) (onNewest assocTm))
      (.let₂ (.bv 0) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest assocTm))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) assocTm_hasType
  have t2 : Eqv pe Γ₀ Γ3 (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest (assocTm (Φ := Φ))))
      (.let₂ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (by tc) (onNewest_hasType assocTm_hasType))
      (by tc)
  have t3 : Eqv pe Γ₀ Γ3
      (.let₂ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        : Tm Empty Φ 3)
      (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 3)))) T :=
    pair_subst pe (A := product Y Z) (B := X) (by tc) (by tc) (by tc) .bv .bv
  exact t1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (t2.trans t3))

/-- `α ≫ (σ ≫ α)` in normal form. -/
theorem hex_fwd_left {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product (product X Y) Z))
      (.let₁ (assocTm (Φ := Φ)) (Tm.underBinder
        (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 3)))))))
      (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 0) (.pair (.bv 2) (.bv 1)))))
      (product Y (product Z X)) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := product Y (product Z X)
  let N : Tm Empty Φ 1 := .let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 3))))
  have hN : HasType Φ Γ₀ (.snoc .nil (product X (product Y Z))) N T := hexFwdTail_hasType
  let Γ1 := BoundCtx.nil.snoc (product (product X Y) Z)
  let Γ3 := (Γ1.snoc (product X Y)).snoc Z
  let Γ5 := (Γ3.snoc X).snoc Y
  have a1 : Eqv pe Γ₀ Γ1 (.let₁ (assocTm (Φ := Φ)) (onNewest N))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))) (onNewest N))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) hN
  have a2 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))) (onNewest N))
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest N))) T :=
    WhiskerProofs.after_destructuring pe (.bv (ι := 1)) (by tc) hN
  have a3 : Eqv pe Γ₀ Γ5 (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest N))
      (.let₂ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 3))))) T :=
    .ax (.structural (.letBeta (.pair .bv (.pair .bv .bv)))) (.let₁ (by tc) (onNewest_hasType hN))
      (by tc)
  have a4 : Eqv pe Γ₀ Γ5
      (.let₂ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 3)))) : Tm Empty Φ 5)
      (.let₂ (.pair (.bv 0) (.bv 2)) (.pair (.bv 1) (.pair (.bv 0) (.bv 3)))) T :=
    pair_subst pe (A := X) (B := product Y Z) (by tc) (by tc) (by tc) .bv (.pair .bv .bv)
  have a5 : Eqv pe Γ₀ Γ5
      (.let₂ (.pair (.bv 0) (.bv 2)) (.pair (.bv 1) (.pair (.bv 0) (.bv 3))) : Tm Empty Φ 5)
      (.pair (.bv 0) (.pair (.bv 2) (.bv 1))) T :=
    pair_subst pe (A := Y) (B := Z) (by tc) (by tc) (by tc) .bv .bv
  exact a1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (a2.trans
    (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1))) (a3.trans (a4.trans a5)))))

/-- `α ≫ Y ◁ σ` in normal form. -/
theorem hex_fwd_tail' {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product (product Y X) Z))
      (.let₁ (assocTm (Φ := Φ)) (Tm.underBinder (leftTm swapTm)))
      (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 2) (.bv 0)))))
      (product Y (product Z X)) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := product Y (product Z X)
  let Γ1 := BoundCtx.nil.snoc (product (product Y X) Z)
  let Γ3 := (Γ1.snoc (product Y X)).snoc Z
  let Γ5 := (Γ3.snoc Y).snoc X
  have b1 : Eqv pe Γ₀ Γ1 (.let₁ (assocTm (Φ := Φ)) (onNewest (leftTm swapTm)))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        (onNewest (leftTm swapTm)))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) (leftTm_hasType swapTm_hasType)
  have b2 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        (onNewest (leftTm (swapTm (Φ := Φ)))))
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (onNewest (leftTm swapTm)))) T :=
    WhiskerProofs.after_destructuring pe (.bv (ι := 1)) (by tc) (leftTm_hasType swapTm_hasType)
  have b3 : Eqv pe Γ₀ Γ5
      (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest (leftTm (swapTm (Φ := Φ)))))
      (.let₁ (.let₂ (.pair (.bv 0) (.bv 2)) (.pair (.bv 0) (.bv 1))) (.pair (.bv 2) (.bv 0))) T :=
    WhiskerProofs.let_left_pair pe swapTm_hasType
      (HasType.bv (β := Γ5) (ι := 1)) (.pair (.bv (ι := 0)) (.bv (ι := 2))) .bv (.pair .bv .bv)
  have b4 : Eqv pe Γ₀ Γ5 (.let₂ (.pair (.bv 0) (.bv 2)) (.pair (.bv 0) (.bv 1)) : Tm Empty Φ 5)
      (.pair (.bv 2) (.bv 0)) (product Z X) :=
    pair_subst pe (A := X) (B := Z) (by tc) (by tc) (by tc) .bv .bv
  have b5 : Eqv pe Γ₀ Γ5 (.let₁ (.pair (.bv 2) (.bv 0)) (.pair (.bv 2) (.bv 0)) : Tm Empty Φ 5)
      (.pair (.bv 1) (.pair (.bv 2) (.bv 0))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (by tc) (by tc)
  exact b1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (b2.trans
    (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1)))
      (b3.trans ((LocallyNameless.Equiv.let₁ b4 (.refl (by tc))).trans b5)))))

/-- `σ ▷ Z ≫ (α ≫ Y ◁ σ)` in normal form. -/
theorem hex_fwd_right {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product (product X Y) Z))
      (.let₁ (rightTm (swapTm (Φ := Φ))) (Tm.underBinder
        (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 2) (.bv 0)))))))
      (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 0) (.pair (.bv 2) (.bv 1)))))
      (product Y (product Z X)) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := product Y (product Z X)
  let N : Tm Empty Φ 1 := .let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 2) (.bv 0))))
  have hN : HasType Φ Γ₀ (.snoc .nil (product (product Y X) Z)) N T := hexFwdTail'_hasType
  let Γ1 := BoundCtx.nil.snoc (product (product X Y) Z)
  let Γ3 := (Γ1.snoc (product X Y)).snoc Z
  let Γ5 := (Γ3.snoc X).snoc Y
  have c1 := WhiskerProofs.after_destructuring pe (HasType.bv (β := Γ1) (ι := 0))
    (rightBody_hasType (Z := Z) (swapTm_hasType (X := X) (Y := Y))) hN
  have c2 : Eqv pe Γ₀ Γ3 (.let₁ (rightBody swapTm) (onNewest N))
      (.let₁ (.let₂ (.bv 1) (.pair (.bv 0) (.bv 1))) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest N))) T := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (rightBody_hasType (Z := Z) (swapTm_hasType (X := X) (Y := Y)))
        (onNewest_hasType (β := Γ3) hN))
      (.let₁ (onSecond_hasType swapTm_hasType) (.let₁ (.pair .bv (.bv (ι := 1)))
        (HasType.underBinder (onNewest_hasType hN))))
    rwa [WhiskerProofs.underBinder_onNewest] at e
  have c3 : Eqv pe Γ₀ (Γ3.snoc (product Y X)) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest N))
      (.let₂ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 2) (.bv 0))))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (by tc) (onNewest_hasType hN)) (by tc)
  have c4 : Eqv pe Γ₀ (Γ3.snoc (product Y X))
      (.let₂ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 2) (.bv 0))))
        : Tm Empty Φ 4)
      (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 3) (.bv 0)))) T :=
    pair_subst pe (A := product Y X) (B := Z) (by tc) (by tc) (by tc) .bv .bv
  have c5 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (.pair (.bv 0) (.bv 1))) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 3) (.bv 0))))
        : Tm Empty Φ 3)
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 5) (.bv 0))))))
      T :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have c6 : Eqv pe Γ₀ Γ5
      (.let₁ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 5) (.bv 0))))
        : Tm Empty Φ 5)
      (.let₂ (.pair (.bv 0) (.bv 1)) (.pair (.bv 1) (.pair (.bv 4) (.bv 0)))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (by tc) (by tc)
  have c7 : Eqv pe Γ₀ Γ5
      (.let₂ (.pair (.bv 0) (.bv 1)) (.pair (.bv 1) (.pair (.bv 4) (.bv 0))) : Tm Empty Φ 5)
      (.pair (.bv 0) (.pair (.bv 2) (.bv 1))) T :=
    pair_subst pe (A := Y) (B := X) (by tc) (by tc) (by tc) .bv .bv
  exact c1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (c2.trans
    ((LocallyNameless.Equiv.let₁ (.refl (onSecond_hasType swapTm_hasType)) (c3.trans c4)).trans
      (c5.trans (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1))) (c6.trans c7))))))

/-- `σ ≫ α⁻¹` in normal form. -/
theorem hex_rev_tail {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product (product X Y) Z))
      (.let₁ (swapTm (Φ := Φ)) (Tm.underBinder assocInvTm))
      (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.pair (.bv 2) (.bv 1)) (.bv 0))))
      (product (product Z X) Y) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := product (product Z X) Y
  let Γ3 := ((BoundCtx.nil.snoc (product (product X Y) Z)).snoc (product X Y)).snoc Z
  have t1 : Eqv pe Γ₀ (.snoc .nil (product (product X Y) Z))
      (.let₁ (swapTm (Φ := Φ)) (onNewest assocInvTm))
      (.let₂ (.bv 0) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest assocInvTm))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) assocInvTm_hasType
  have t2 : Eqv pe Γ₀ Γ3 (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest (assocInvTm (Φ := Φ))))
      (.let₂ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv)))
      (.let₁ (by tc) (onNewest_hasType assocInvTm_hasType)) (by tc)
  have t3 : Eqv pe Γ₀ Γ3
      (.let₂ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))
        : Tm Empty Φ 3)
      (.let₂ (.bv 1) (.pair (.pair (.bv 2) (.bv 1)) (.bv 0))) T :=
    pair_subst pe (A := Z) (B := product X Y) (by tc) (by tc) (by tc) .bv .bv
  exact t1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (t2.trans t3))

/-- `α⁻¹ ≫ (σ ≫ α⁻¹)` in normal form. -/
theorem hex_rev_left {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X (product Y Z)))
      (.let₁ (assocInvTm (Φ := Φ)) (Tm.underBinder
        (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.pair (.bv 2) (.bv 1)) (.bv 0))))))
      (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.pair (.bv 0) (.bv 3)) (.bv 1))))
      (product (product Z X) Y) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := product (product Z X) Y
  let N : Tm Empty Φ 1 := .let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.pair (.bv 2) (.bv 1)) (.bv 0)))
  have hN : HasType Φ Γ₀ (.snoc .nil (product (product X Y) Z)) N T := hexRevTail_hasType
  let Γ1 := BoundCtx.nil.snoc (product X (product Y Z))
  let Γ3 := (Γ1.snoc X).snoc (product Y Z)
  let Γ5 := (Γ3.snoc Y).snoc Z
  have a1 : Eqv pe Γ₀ Γ1 (.let₁ (assocInvTm (Φ := Φ)) (onNewest N))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))) (onNewest N))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) hN
  have a2 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))) (onNewest N))
      (.let₂ (.bv 0) (.let₁ (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)) (onNewest N))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) hN
  have a3 : Eqv pe Γ₀ Γ5 (.let₁ (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)) (onNewest N))
      (.let₂ (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))
        (.let₂ (.bv 1) (.pair (.pair (.bv 2) (.bv 1)) (.bv 0)))) T :=
    .ax (.structural (.letBeta (.pair (.pair .bv .bv) .bv))) (.let₁ (by tc) (onNewest_hasType hN))
      (by tc)
  have a4 : Eqv pe Γ₀ Γ5
      (.let₂ (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))
        (.let₂ (.bv 1) (.pair (.pair (.bv 2) (.bv 1)) (.bv 0))) : Tm Empty Φ 5)
      (.let₂ (.pair (.bv 3) (.bv 1)) (.pair (.pair (.bv 2) (.bv 1)) (.bv 0))) T :=
    pair_subst pe (A := product X Y) (B := Z) (by tc) (by tc) (by tc) (.pair .bv .bv) .bv
  have a5 : Eqv pe Γ₀ Γ5
      (.let₂ (.pair (.bv 3) (.bv 1)) (.pair (.pair (.bv 2) (.bv 1)) (.bv 0)) : Tm Empty Φ 5)
      (.pair (.pair (.bv 0) (.bv 3)) (.bv 1)) T :=
    pair_subst pe (A := X) (B := Y) (by tc) (by tc) (by tc) .bv .bv
  exact a1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (a2.trans
    (LocallyNameless.Equiv.let₂ (.refl .bv) (a3.trans (a4.trans a5)))))

/-- `α⁻¹ ≫ σ ▷ Y` in normal form. -/
theorem hex_rev_tail' {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X (product Z Y)))
      (.let₁ (assocInvTm (Φ := Φ)) (Tm.underBinder (rightTm swapTm)))
      (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.pair (.bv 1) (.bv 3)) (.bv 0))))
      (product (product Z X) Y) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := product (product Z X) Y
  let Γ1 := BoundCtx.nil.snoc (product X (product Z Y))
  let Γ3 := (Γ1.snoc X).snoc (product Z Y)
  let Γ5 := (Γ3.snoc Z).snoc Y
  have b1 : Eqv pe Γ₀ Γ1 (.let₁ (assocInvTm (Φ := Φ)) (onNewest (rightTm swapTm)))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))
        (onNewest (rightTm swapTm)))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) (rightTm_hasType swapTm_hasType)
  have b2 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))
        (onNewest (rightTm (swapTm (Φ := Φ)))))
      (.let₂ (.bv 0) (.let₁ (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))
        (onNewest (rightTm swapTm)))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) (rightTm_hasType swapTm_hasType)
  have b3 : Eqv pe Γ₀ Γ5
      (.let₁ (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)) (onNewest (rightTm (swapTm (Φ := Φ)))))
      (.let₁ (.let₂ (.pair (.bv 3) (.bv 1)) (.pair (.bv 0) (.bv 1))) (.pair (.bv 0) (.bv 1))) T :=
    WhiskerProofs.let_right_pair pe swapTm_hasType
      (.pair (HasType.bv (β := Γ5) (ι := 3)) (.bv (ι := 1))) (.bv (ι := 0)) (.pair .bv .bv) .bv
  have b4 : Eqv pe Γ₀ Γ5 (.let₂ (.pair (.bv 3) (.bv 1)) (.pair (.bv 0) (.bv 1)) : Tm Empty Φ 5)
      (.pair (.bv 1) (.bv 3)) (product Z X) :=
    pair_subst pe (A := X) (B := Z) (by tc) (by tc) (by tc) .bv .bv
  have b5 : Eqv pe Γ₀ Γ5 (.let₁ (.pair (.bv 1) (.bv 3)) (.pair (.bv 0) (.bv 1)) : Tm Empty Φ 5)
      (.pair (.pair (.bv 1) (.bv 3)) (.bv 0)) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (by tc) (by tc)
  exact b1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (b2.trans
    (LocallyNameless.Equiv.let₂ (.refl .bv)
      (b3.trans ((LocallyNameless.Equiv.let₁ b4 (.refl (by tc))).trans b5)))))

/-- `X ◁ σ ≫ (α⁻¹ ≫ σ ▷ Y)` in normal form. -/
theorem hex_rev_right {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X (product Y Z)))
      (.let₁ (leftTm (swapTm (Φ := Φ))) (Tm.underBinder
        (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.pair (.bv 1) (.bv 3)) (.bv 0))))))
      (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.pair (.bv 0) (.bv 3)) (.bv 1))))
      (product (product Z X) Y) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := product (product Z X) Y
  let N : Tm Empty Φ 1 := .let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.pair (.bv 1) (.bv 3)) (.bv 0)))
  have hN : HasType Φ Γ₀ (.snoc .nil (product X (product Z Y))) N T := hexRevTail'_hasType
  let Γ1 := BoundCtx.nil.snoc (product X (product Y Z))
  let Γ3 := (Γ1.snoc X).snoc (product Y Z)
  let Γ5 := (Γ3.snoc Y).snoc Z
  have c1 := WhiskerProofs.after_destructuring pe (HasType.bv (β := Γ1) (ι := 0))
    (leftBody_hasType (Z := X) (swapTm_hasType (X := Y) (Y := Z))) hN
  have c2 : Eqv pe Γ₀ Γ3 (.let₁ (leftBody swapTm) (onNewest N))
      (.let₁ (.let₂ (.bv 0) (.pair (.bv 0) (.bv 1))) (.let₁ (.pair (.bv 2) (.bv 0)) (onNewest N))) T := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (leftBody_hasType (Z := X) (swapTm_hasType (X := Y) (Y := Z)))
        (onNewest_hasType (β := Γ3) hN))
      (.let₁ (onNewest_hasType swapTm_hasType) (.let₁ (.pair (.bv (ι := 2)) .bv)
        (HasType.underBinder (onNewest_hasType hN))))
    rwa [WhiskerProofs.underBinder_onNewest] at e
  have c3 : Eqv pe Γ₀ (Γ3.snoc (product Z Y)) (.let₁ (.pair (.bv 2) (.bv 0)) (onNewest N))
      (.let₂ (.pair (.bv 2) (.bv 0)) (.let₂ (.bv 0) (.pair (.pair (.bv 1) (.bv 3)) (.bv 0)))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (by tc) (onNewest_hasType hN)) (by tc)
  have c4 : Eqv pe Γ₀ (Γ3.snoc (product Z Y))
      (.let₂ (.pair (.bv 2) (.bv 0)) (.let₂ (.bv 0) (.pair (.pair (.bv 1) (.bv 3)) (.bv 0)))
        : Tm Empty Φ 4)
      (.let₂ (.bv 0) (.pair (.pair (.bv 1) (.bv 4)) (.bv 0))) T :=
    pair_subst pe (A := X) (B := product Z Y) (by tc) (by tc) (by tc) .bv .bv
  have c5 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 0) (.pair (.bv 0) (.bv 1))) (.let₂ (.bv 0) (.pair (.pair (.bv 1) (.bv 4)) (.bv 0)))
        : Tm Empty Φ 3)
      (.let₂ (.bv 0) (.let₁ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.pair (.pair (.bv 1) (.bv 6)) (.bv 0)))))
      T :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have c6 : Eqv pe Γ₀ Γ5
      (.let₁ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.pair (.pair (.bv 1) (.bv 6)) (.bv 0)))
        : Tm Empty Φ 5)
      (.let₂ (.pair (.bv 0) (.bv 1)) (.pair (.pair (.bv 1) (.bv 5)) (.bv 0))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (by tc) (by tc)
  have c7 : Eqv pe Γ₀ Γ5
      (.let₂ (.pair (.bv 0) (.bv 1)) (.pair (.pair (.bv 1) (.bv 5)) (.bv 0)) : Tm Empty Φ 5)
      (.pair (.pair (.bv 0) (.bv 3)) (.bv 1)) T :=
    pair_subst pe (A := Z) (B := Y) (by tc) (by tc) (by tc) .bv .bv
  exact c1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (c2.trans
    ((LocallyNameless.Equiv.let₁ (.refl (onNewest_hasType swapTm_hasType)) (c3.trans c4)).trans
      (c5.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (c6.trans c7))))))

end Silmaril.Isotope.LetCase.Syntactic.BraidingProofs
