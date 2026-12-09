module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Associator.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Unitors
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Initial

/-! # Proofs: the native associator -/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.AssociatorProofs

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm Pure)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- A pure pair destructures by substitution. -/
theorem pair_subst {n : Nat} {β : BoundCtx τ n} {A B C : τ} {a b : Tm Empty Φ n}
    {c : Tm Empty Φ (n + 2)} (ha : HasType Φ Γ₀ β a A) (hb : HasType Φ Γ₀ β b B)
    (hc : HasType Φ Γ₀ ((β.snoc A).snoc B) c C) (hpa : Pure pe a) (hpb : Pure pe b) :
    Eqv pe Γ₀ β (.let₂ (.pair a b) c) (Tm.instantiate (Tm.instantiate c (Tm.lift b)) a) C := by
  have h₁ := HasType.instantiate hc (HasType.lift hb)
  refine (LocallyNameless.Equiv.ax (.structural (.pairBeta a b c)) (.let₂ (.pair ha hb) hc)
    (.let₁ ha (.let₁ (HasType.lift hb) hc))).trans ?_
  refine (LocallyNameless.Equiv.let₁ (.refl ha)
    (.ax (.structural (.letBeta (hpb.rename _))) (.let₁ (HasType.lift hb) hc) h₁)).trans ?_
  exact .ax (.structural (.letBeta hpa)) (.let₁ ha h₁) (HasType.instantiate h₁ ha)

/-- Type a concrete structural term by its constructors. -/
local macro "tc" : tactic => `(tactic| repeat (first | exact HasType.bv | exact HasType.unit | apply HasType.pair | apply HasType.let₁ | apply HasType.let₂))

/-- A pair with a pure right component sequences its left component. -/
theorem pair_as_let_left {n : Nat} {β : BoundCtx τ n} {A B : τ} {a b : Tm Empty Φ n}
    (ha : HasType Φ Γ₀ β a A) (hb : HasType Φ Γ₀ β b B) (hpb : Pure pe b) :
    Eqv pe Γ₀ β (.pair a b) (.let₁ a (.pair (.bv 0) (Tm.lift b))) (product A B) := by
  have hp : HasType Φ Γ₀ β (.pair a b) (product A B) := .pair ha hb
  have body : HasType Φ Γ₀ ((β.snoc A).snoc B) (.pair (.bv 1) (.bv 0)) (product A B) :=
    .pair (.bv (ι := 1)) .bv
  refine (LocallyNameless.Equiv.symm (.ax (.structural (.pairEta _)) (.let₂ hp body) hp)).trans ?_
  refine (LocallyNameless.Equiv.ax (.structural (.pairBeta a b _)) (.let₂ hp body)
    (.let₁ ha (.let₁ (HasType.lift hb) body))).trans ?_
  exact .let₁ (.refl ha) (.ax (.structural (.letBeta (hpb.rename _)))
    (.let₁ (HasType.lift hb) body) (.pair .bv (HasType.lift hb)))

/-- A pair with a pure left component sequences its right component. -/
theorem pair_as_let_right {n : Nat} {β : BoundCtx τ n} {A B : τ} {a b : Tm Empty Φ n}
    (ha : HasType Φ Γ₀ β a A) (hb : HasType Φ Γ₀ β b B) (hpa : Pure pe a) :
    Eqv pe Γ₀ β (.pair a b) (.let₁ b (.pair (Tm.lift a) (.bv 0))) (product A B) := by
  have hp : HasType Φ Γ₀ β (.pair a b) (product A B) := .pair ha hb
  have body : HasType Φ Γ₀ ((β.snoc A).snoc B) (.pair (.bv 1) (.bv 0)) (product A B) :=
    .pair (.bv (ι := 1)) .bv
  have inner : HasType Φ Γ₀ (β.snoc A) (.let₁ (Tm.lift b) (.pair (.bv 1) (.bv 0))) (product A B) :=
    .let₁ (HasType.lift hb) body
  refine (LocallyNameless.Equiv.symm (.ax (.structural (.pairEta _)) (.let₂ hp body) hp)).trans ?_
  refine (LocallyNameless.Equiv.ax (.structural (.pairBeta a b _)) (.let₂ hp body)
    (.let₁ ha inner)).trans ?_
  have e := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta hpa)) (.let₁ ha inner)
    (HasType.instantiate inner ha)
  have hi : Tm.instantiate (Tm.let₁ (Tm.lift b) (.pair (.bv 1) (.bv 0)) : Tm Empty Φ (n + 1)) a =
      .let₁ b (.pair (Tm.lift a) (.bv 0)) := by
    change Tm.let₁ (Tm.instantiate (Tm.lift b) a) _ = _
    rw [InitialProofs.instantiate_lift]
    rfl
  rwa [hi] at e

/-- Destructuring a product variable and re-pairing with a later variable. -/
theorem pair_let_left {n : Nat} {β : BoundCtx τ n} {A B C : τ} :
    Eqv pe Γ₀ ((β.snoc (product A B)).snoc C)
      (.let₂ (.bv 1) (.pair (.pair (.bv 1) (.bv 0)) (.bv 2)) : Tm Empty Φ (n + 2))
      (.pair (.bv 1) (.bv 0)) (product (product A B) C) := by
  have s1 : Eqv pe Γ₀ ((β.snoc (product A B)).snoc C) (.pair (.bv 1) (.bv 0) : Tm Empty Φ (n + 2))
      (.pair (.let₂ (.bv 1) (.pair (.bv 1) (.bv 0))) (.bv 0)) (product (product A B) C) :=
    .pair (LocallyNameless.Equiv.symm (.ax (.structural (.pairEta _)) (by tc) (by tc))) (.refl .bv)
  have s2 := pair_as_let_left pe (a := (.let₂ (.bv 1) (.pair (.bv 1) (.bv 0)) : Tm Empty Φ (n + 2)))
    (b := .bv 0) (β := (β.snoc (product A B)).snoc C) (A := product A B) (B := C) (by tc) .bv .bv
  have s3 : Eqv pe Γ₀ ((β.snoc (product A B)).snoc C)
      (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.bv 0))) (.pair (.bv 0) (.bv 1)) : Tm Empty Φ (n + 2))
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.bv 0)) (.pair (.bv 0) (.bv 3))))
      (product (product A B) C) :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have s4 : Eqv pe Γ₀ ((β.snoc (product A B)).snoc C)
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.bv 0)) (.pair (.bv 0) (.bv 3))) : Tm Empty Φ (n + 2))
      (.let₂ (.bv 1) (.pair (.pair (.bv 1) (.bv 0)) (.bv 2))) (product (product A B) C) :=
    .let₂ (.refl .bv) (.ax (.structural (.letBeta (.pair .bv .bv))) (by tc) (by tc))
  exact LocallyNameless.Equiv.symm (s1.trans (s2.trans (s3.trans s4)))

/-- Destructuring a product variable and re-pairing with an earlier variable. -/
theorem pair_let_right {n : Nat} {β : BoundCtx τ n} {A B C : τ} :
    Eqv pe Γ₀ ((β.snoc A).snoc (product B C))
      (.let₂ (.bv 0) (.pair (.bv 3) (.pair (.bv 1) (.bv 0))) : Tm Empty Φ (n + 2))
      (.pair (.bv 1) (.bv 0)) (product A (product B C)) := by
  have s1 : Eqv pe Γ₀ ((β.snoc A).snoc (product B C)) (.pair (.bv 1) (.bv 0) : Tm Empty Φ (n + 2))
      (.pair (.bv 1) (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0)))) (product A (product B C)) :=
    .pair (.refl (.bv (ι := 1))) (LocallyNameless.Equiv.symm (.ax (.structural (.pairEta _)) (by tc) (by tc)))
  have s2 := pair_as_let_right pe (a := (.bv 1 : Tm Empty Φ (n + 2)))
    (b := .let₂ (.bv 0) (.pair (.bv 1) (.bv 0))) (β := (β.snoc A).snoc (product B C)) (A := A)
    (B := product B C) (.bv (ι := 1)) (by tc) .bv
  have s3 : Eqv pe Γ₀ ((β.snoc A).snoc (product B C))
      (.let₁ (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0))) (.pair (.bv 2) (.bv 0)) : Tm Empty Φ (n + 2))
      (.let₂ (.bv 0) (.let₁ (.pair (.bv 1) (.bv 0)) (.pair (.bv 4) (.bv 0))))
      (product A (product B C)) :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have s4 : Eqv pe Γ₀ ((β.snoc A).snoc (product B C))
      (.let₂ (.bv 0) (.let₁ (.pair (.bv 1) (.bv 0)) (.pair (.bv 4) (.bv 0))) : Tm Empty Φ (n + 2))
      (.let₂ (.bv 0) (.pair (.bv 3) (.pair (.bv 1) (.bv 0)))) (product A (product B C)) :=
    .let₂ (.refl .bv) (.ax (.structural (.letBeta (.pair .bv .bv))) (by tc) (by tc))
  exact LocallyNameless.Equiv.symm (s1.trans (s2.trans (s3.trans s4)))

theorem assocTm_pure : Pure pe (assocTm (Φ := Φ)) := .let₂ .bv (.let₂ .bv (.pair .bv (.pair .bv .bv)))

theorem assocInvTm_pure : Pure pe (assocInvTm (Φ := Φ)) := .let₂ .bv (.let₂ .bv (.pair (.pair .bv .bv) .bv))

/-- `α ≫ α⁻¹ = 𝟙`. -/
theorem assoc_assocInv {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product (product X Y) Z))
      (.let₁ (assocTm (Φ := Φ)) (Tm.underBinder assocInvTm)) (.bv 0) (product (product X Y) Z) := by
  let P := product (product X Y) Z
  let Γ3 := ((BoundCtx.nil.snoc P).snoc (product X Y)).snoc Z
  let Γ5 := (Γ3.snoc X).snoc Y
  have e1 : Eqv pe Γ₀ (.snoc .nil P) (.let₁ (assocTm (Φ := Φ)) (Tm.underBinder assocInvTm))
      (.let₂ assocTm (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))) P :=
    .ax (.structural (.letBeta (assocTm_pure pe))) (.let₁ assocTm_hasType
      (HasType.underBinder assocInvTm_hasType)) (by tc)
  have e2 : Eqv pe Γ₀ (.snoc .nil P)
      (.let₂ (assocTm (Φ := Φ)) (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))))
      (.let₁ assocTm (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))))) P :=
    .ax (.sequencing (.bindPair _ _)) (by tc) (by tc)
  have e3 : Eqv pe Γ₀ (.snoc .nil P)
      (.let₁ (assocTm (Φ := Φ)) (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))))) P :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have f1 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))) : Tm Empty Φ 3)
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))))) P :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have g1 : Eqv pe Γ₀ Γ5
      (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))) : Tm Empty Φ 5)
      (.let₂ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))) P :=
    .ax (.structural (.letBeta (.pair .bv (.pair .bv .bv)))) (by tc) (by tc)
  have g2 : Eqv pe Γ₀ Γ5
      (.let₂ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))) : Tm Empty Φ 5)
      (.let₂ (.pair (.bv 0) (.bv 2)) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))) P :=
    pair_subst pe (A := X) (B := product Y Z) (by tc) (by tc) (by tc) .bv (.pair .bv .bv)
  have g3 : Eqv pe Γ₀ Γ5
      (.let₂ (.pair (.bv 0) (.bv 2)) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)) : Tm Empty Φ 5)
      (.pair (.pair (.bv 1) (.bv 0)) (.bv 2)) P :=
    pair_subst pe (A := Y) (B := Z) (by tc) (by tc) (by tc) .bv .bv
  have f2 : Eqv pe Γ₀ Γ3
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))))) : Tm Empty Φ 3)
      (.pair (.bv 1) (.bv 0)) P :=
    (LocallyNameless.Equiv.let₂ (.refl .bv) (g1.trans (g2.trans g3))).trans (pair_let_left pe)
  have e4 : Eqv pe Γ₀ (.snoc .nil P) (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0)) : Tm Empty Φ 1) (.bv 0) P :=
    .ax (.structural (.pairEta _)) (by tc) .bv
  exact e1.trans (e2.trans (e3.trans ((LocallyNameless.Equiv.let₂ (.refl .bv) (f1.trans f2)).trans e4)))

/-- `α⁻¹ ≫ α = 𝟙`. -/
theorem assocInv_assoc {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X (product Y Z)))
      (.let₁ (assocInvTm (Φ := Φ)) (Tm.underBinder assocTm)) (.bv 0) (product X (product Y Z)) := by
  let Q := product X (product Y Z)
  let Γ3 := ((BoundCtx.nil.snoc Q).snoc X).snoc (product Y Z)
  let Γ5 := (Γ3.snoc Y).snoc Z
  have e1 : Eqv pe Γ₀ (.snoc .nil Q) (.let₁ (assocInvTm (Φ := Φ)) (Tm.underBinder assocTm))
      (.let₂ assocInvTm (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))) Q :=
    .ax (.structural (.letBeta (assocInvTm_pure pe))) (.let₁ assocInvTm_hasType
      (HasType.underBinder assocTm_hasType)) (by tc)
  have e2 : Eqv pe Γ₀ (.snoc .nil Q)
      (.let₂ (assocInvTm (Φ := Φ)) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))))
      (.let₁ assocInvTm (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))))) Q :=
    .ax (.sequencing (.bindPair _ _)) (by tc) (by tc)
  have e3 : Eqv pe Γ₀ (.snoc .nil Q)
      (.let₁ (assocInvTm (Φ := Φ)) (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))
        (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))))) Q :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have f1 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))
        (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))) : Tm Empty Φ 3)
      (.let₂ (.bv 0) (.let₁ (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))
        (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))))) Q :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have g1 : Eqv pe Γ₀ Γ5
      (.let₁ (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))
        (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))) : Tm Empty Φ 5)
      (.let₂ (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))
        (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))) Q :=
    .ax (.structural (.letBeta (.pair (.pair .bv .bv) .bv))) (by tc) (by tc)
  have g2 : Eqv pe Γ₀ Γ5
      (.let₂ (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))
        (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))) : Tm Empty Φ 5)
      (.let₂ (.pair (.bv 3) (.bv 1)) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))) Q :=
    pair_subst pe (A := product X Y) (B := Z) (by tc) (by tc) (by tc) (.pair .bv .bv) .bv
  have g3 : Eqv pe Γ₀ Γ5
      (.let₂ (.pair (.bv 3) (.bv 1)) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) : Tm Empty Φ 5)
      (.pair (.bv 3) (.pair (.bv 1) (.bv 0))) Q :=
    pair_subst pe (A := X) (B := Y) (by tc) (by tc) (by tc) .bv .bv
  have f2 : Eqv pe Γ₀ Γ3
      (.let₂ (.bv 0) (.let₁ (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))
        (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))))) : Tm Empty Φ 3)
      (.pair (.bv 1) (.bv 0)) Q :=
    (LocallyNameless.Equiv.let₂ (.refl .bv) (g1.trans (g2.trans g3))).trans (pair_let_right pe)
  have e4 : Eqv pe Γ₀ (.snoc .nil Q) (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0)) : Tm Empty Φ 1) (.bv 0) Q :=
    .ax (.structural (.pairEta _)) (by tc) .bv
  exact e1.trans (e2.trans (e3.trans ((LocallyNameless.Equiv.let₂ (.refl .bv) (f1.trans f2)).trans e4)))

/-! ## Naturality -/

theorem onSecond_rightTm {n : Nat} (f : Tm Empty Φ 1) :
    onSecond (n := n) (rightTm f) = .let₂ (.bv 1) (rightBody f) := by
  show Tm.let₂ _ (Tm.let₁ (Tm.rename _ (Tm.rename _ f)) _) = _
  rw [Tm.rename_comp]
  rfl

/-- Associator naturality in the left argument, at the term level. -/
theorem assoc_natural_left {X X' Y Z : τ} {f : Tm Empty Φ 1}
    (hf : HasType Φ Γ₀ (.snoc .nil X) f X') :
    Eqv pe Γ₀ (.snoc .nil (product (product X Y) Z))
      (.let₁ (rightTm (rightTm f)) (Tm.underBinder assocTm))
      (.let₁ assocTm (Tm.underBinder (rightTm f))) (product X' (product Y Z)) := by
  rw [WhiskerProofs.underBinder_eq_onNewest, WhiskerProofs.underBinder_eq_onNewest]
  let T := product X' (product Y Z)
  let Γ1 := BoundCtx.nil.snoc (product (product X Y) Z)
  let Γ3 := (Γ1.snoc (product X Y)).snoc Z
  let Γ5 := (Γ3.snoc X).snoc Y
  -- left side
  have l1 : Eqv pe Γ₀ Γ1 (.let₁ (rightTm (rightTm f)) (onNewest assocTm))
      (.let₂ (.bv 0) (.let₁ (rightBody (rightTm f)) (onNewest assocTm))) T :=
    WhiskerProofs.after_destructuring pe .bv (rightBody_hasType (rightTm_hasType hf))
      assocTm_hasType
  have l2 : Eqv pe Γ₀ Γ3 (.let₁ (rightBody (rightTm f)) (onNewest assocTm))
      (.let₁ (onSecond (rightTm f)) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest assocTm))) T := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (rightBody_hasType (Z := Z) (rightTm_hasType (Z := Y) hf))
        (onNewest_hasType (β := Γ3) assocTm_hasType))
      (.let₁ (onSecond_hasType (rightTm_hasType hf))
        (.let₁ (.pair .bv (.bv (ι := 1))) (HasType.underBinder (onNewest_hasType assocTm_hasType))))
    rwa [WhiskerProofs.underBinder_onNewest] at e
  have l3a : Eqv pe Γ₀ (Γ3.snoc (product X' Y))
      (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest assocTm) : Tm Empty Φ 4)
      (.let₂ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (.pair .bv (.bv (ι := 1)))
      (onNewest_hasType assocTm_hasType)) (by tc)
  have l3b : Eqv pe Γ₀ (Γ3.snoc (product X' Y))
      (.let₂ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        : Tm Empty Φ 4)
      (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 3)))) T :=
    pair_subst pe (A := product X' Y) (B := Z) (by tc) (by tc) (by tc) .bv .bv
  have l4 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (rightBody f)) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 3)))))
      (.let₂ (.bv 1) (.let₁ (rightBody f) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 5))))))
      T :=
    .ax (.sequencing (.bindLetPair _ _ _))
      (.let₁ (.let₂ (.bv (ι := 1)) (rightBody_hasType hf)) (by tc))
      (.let₂ (.bv (ι := 1)) (.let₁ (rightBody_hasType hf) (by tc)))
  have l5 : Eqv pe Γ₀ Γ5
      (.let₁ (rightBody f) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 5)))))
      (.let₁ (onSecond f) (.let₁ (.pair (.bv 0) (.bv 1))
        (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 6)))))) T :=
    .ax (.sequencing (.bindLet _ _ _)) (.let₁ (rightBody_hasType hf) (by tc))
      (.let₁ (onSecond_hasType hf) (by tc))
  have l6a : Eqv pe Γ₀ (Γ5.snoc X')
      (.let₁ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 6))))
        : Tm Empty Φ 6)
      (.let₂ (.pair (.bv 0) (.bv 1)) (.pair (.bv 1) (.pair (.bv 0) (.bv 5)))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (by tc) (by tc)
  have l6b : Eqv pe Γ₀ (Γ5.snoc X')
      (.let₂ (.pair (.bv 0) (.bv 1)) (.pair (.bv 1) (.pair (.bv 0) (.bv 5))) : Tm Empty Φ 6)
      (.pair (.bv 0) (.pair (.bv 1) (.bv 3))) T :=
    pair_subst pe (A := X') (B := Y) (by tc) (by tc) (by tc) .bv .bv
  have lhs : Eqv pe Γ₀ Γ1 (.let₁ (rightTm (rightTm f)) (onNewest assocTm))
      (.let₂ (.bv 0) (.let₂ (.bv 1) (.let₁ (onSecond f) (.pair (.bv 0) (.pair (.bv 1) (.bv 3))))))
      T := by
    refine l1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) ?_)
    refine l2.trans ?_
    refine (LocallyNameless.Equiv.let₁ (.refl (onSecond_hasType (rightTm_hasType hf)))
      (l3a.trans l3b)).trans ?_
    rw [onSecond_rightTm]
    refine l4.trans (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1))) ?_)
    exact l5.trans (LocallyNameless.Equiv.let₁ (.refl (onSecond_hasType hf)) (l6a.trans l6b))
  -- right side
  have r1 : Eqv pe Γ₀ Γ1 (.let₁ assocTm (onNewest (rightTm f)))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        (onNewest (rightTm f)))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) (rightTm_hasType hf)
  have r2 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))) (onNewest (rightTm f)))
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest (rightTm f)))) T :=
    WhiskerProofs.after_destructuring pe (.bv (ι := 1)) (by tc) (rightTm_hasType hf)
  have r3 := WhiskerProofs.let_right_pair pe (Z := product Y Z) hf
    (HasType.bv (β := Γ5) (ι := 1)) (.pair (.bv (ι := 0)) (.bv (ι := 2))) .bv (.pair .bv .bv)
  rw [Tm.bsubst_bv_eq_rename (fun _ => 1) f] at r3
  exact lhs.trans ((r1.trans (LocallyNameless.Equiv.let₂ (.refl .bv)
    (r2.trans (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1))) r3)))).symm)

theorem onSecond_leftTm {n : Nat} (f : Tm Empty Φ 1) :
    onSecond (n := n) (leftTm f) = .let₂ (.bv 1) (leftBody f) := by
  show Tm.let₂ _ (Tm.let₁ (Tm.rename _ (Tm.rename _ f)) _) = _
  rw [Tm.rename_comp]
  rfl

theorem onNewest_leftTm {n : Nat} (f : Tm Empty Φ 1) :
    onNewest (n := n) (leftTm f) = .let₂ (.bv 0) (leftBody f) := by
  show Tm.let₂ _ (Tm.let₁ (Tm.rename _ (Tm.rename _ f)) _) = _
  rw [Tm.rename_comp]
  rfl

/-- Associator naturality in the middle argument, at the term level. -/
theorem assoc_natural_middle {X Y Y' Z : τ} {f : Tm Empty Φ 1}
    (hf : HasType Φ Γ₀ (.snoc .nil Y) f Y') :
    Eqv pe Γ₀ (.snoc .nil (product (product X Y) Z))
      (.let₁ (rightTm (leftTm f)) (Tm.underBinder assocTm))
      (.let₁ assocTm (Tm.underBinder (leftTm (rightTm f)))) (product X (product Y' Z)) := by
  rw [WhiskerProofs.underBinder_eq_onNewest, WhiskerProofs.underBinder_eq_onNewest]
  let T := product X (product Y' Z)
  let Γ1 := BoundCtx.nil.snoc (product (product X Y) Z)
  let Γ3 := (Γ1.snoc (product X Y)).snoc Z
  let Γ5 := (Γ3.snoc X).snoc Y
  -- left side
  have l1 : Eqv pe Γ₀ Γ1 (.let₁ (rightTm (leftTm f)) (onNewest assocTm))
      (.let₂ (.bv 0) (.let₁ (rightBody (leftTm f)) (onNewest assocTm))) T :=
    WhiskerProofs.after_destructuring pe .bv (rightBody_hasType (leftTm_hasType hf))
      assocTm_hasType
  have l2 : Eqv pe Γ₀ Γ3 (.let₁ (rightBody (leftTm f)) (onNewest assocTm))
      (.let₁ (onSecond (leftTm f)) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest assocTm))) T := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (rightBody_hasType (Z := Z) (leftTm_hasType (Z := X) hf))
        (onNewest_hasType (β := Γ3) assocTm_hasType))
      (.let₁ (onSecond_hasType (leftTm_hasType hf))
        (.let₁ (.pair .bv (.bv (ι := 1))) (HasType.underBinder (onNewest_hasType assocTm_hasType))))
    rwa [WhiskerProofs.underBinder_onNewest] at e
  have l3a : Eqv pe Γ₀ (Γ3.snoc (product X Y'))
      (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest assocTm) : Tm Empty Φ 4)
      (.let₂ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (.pair .bv (.bv (ι := 1)))
      (onNewest_hasType assocTm_hasType)) (by tc)
  have l3b : Eqv pe Γ₀ (Γ3.snoc (product X Y'))
      (.let₂ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        : Tm Empty Φ 4)
      (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 3)))) T :=
    pair_subst pe (A := product X Y') (B := Z) (by tc) (by tc) (by tc) .bv .bv
  have l4 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (leftBody f)) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 3)))))
      (.let₂ (.bv 1) (.let₁ (leftBody f) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 5))))))
      T :=
    .ax (.sequencing (.bindLetPair _ _ _))
      (.let₁ (.let₂ (.bv (ι := 1)) (leftBody_hasType hf)) (by tc))
      (.let₂ (.bv (ι := 1)) (.let₁ (leftBody_hasType hf) (by tc)))
  have l5 : Eqv pe Γ₀ Γ5
      (.let₁ (leftBody f) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 5)))))
      (.let₁ (onNewest f) (.let₁ (.pair (.bv 2) (.bv 0))
        (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 6)))))) T :=
    .ax (.sequencing (.bindLet _ _ _)) (.let₁ (leftBody_hasType hf) (by tc))
      (.let₁ (onNewest_hasType hf) (by tc))
  have l6a : Eqv pe Γ₀ (Γ5.snoc Y')
      (.let₁ (.pair (.bv 2) (.bv 0)) (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 6))))
        : Tm Empty Φ 6)
      (.let₂ (.pair (.bv 2) (.bv 0)) (.pair (.bv 1) (.pair (.bv 0) (.bv 5)))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (by tc) (by tc)
  have l6b : Eqv pe Γ₀ (Γ5.snoc Y')
      (.let₂ (.pair (.bv 2) (.bv 0)) (.pair (.bv 1) (.pair (.bv 0) (.bv 5))) : Tm Empty Φ 6)
      (.pair (.bv 2) (.pair (.bv 0) (.bv 3))) T :=
    pair_subst pe (A := X) (B := Y') (by tc) (by tc) (by tc) .bv .bv
  have lhs : Eqv pe Γ₀ Γ1 (.let₁ (rightTm (leftTm f)) (onNewest assocTm))
      (.let₂ (.bv 0) (.let₂ (.bv 1) (.let₁ (onNewest f) (.pair (.bv 2) (.pair (.bv 0) (.bv 3))))))
      T := by
    refine l1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) ?_)
    refine l2.trans ?_
    refine (LocallyNameless.Equiv.let₁ (.refl (onSecond_hasType (leftTm_hasType hf)))
      (l3a.trans l3b)).trans ?_
    rw [onSecond_leftTm]
    refine l4.trans (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1))) ?_)
    exact l5.trans (LocallyNameless.Equiv.let₁ (.refl (onNewest_hasType hf)) (l6a.trans l6b))
  -- right side
  have r1 : Eqv pe Γ₀ Γ1 (.let₁ assocTm (onNewest (leftTm (rightTm f))))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        (onNewest (leftTm (rightTm f))))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) (leftTm_hasType (rightTm_hasType hf))
  have r2 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        (onNewest (leftTm (rightTm f))))
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (onNewest (leftTm (rightTm f))))) T :=
    WhiskerProofs.after_destructuring pe (.bv (ι := 1)) (by tc) (leftTm_hasType (rightTm_hasType hf))
  have r3 := WhiskerProofs.let_left_pair pe (rightTm_hasType (Z := Z) hf)
    (HasType.bv (β := Γ5) (ι := 1)) (.pair (.bv (ι := 0)) (.bv (ι := 2))) .bv (.pair .bv .bv)
  rw [WhiskerProofs.bsubst_rightTm] at r3
  have r4 := WhiskerProofs.right_on_pair pe (Z := Z) hf
    (HasType.bv (β := Γ5) (ι := 0)) (.bv (ι := 2)) .bv .bv
  rw [Tm.bsubst_bv_eq_rename (fun _ => 0) f] at r4
  have r5 : Eqv pe Γ₀ Γ5
      (.let₁ (.let₁ (onNewest f) (.pair (.bv 0) (.bv 3))) (.pair (.bv 2) (.bv 0)))
      (.let₁ (onNewest f) (.let₁ (.pair (.bv 0) (.bv 3)) (.pair (.bv 3) (.bv 0)))) T :=
    .ax (.sequencing (.bindLet _ _ _)) (.let₁ (.let₁ (onNewest_hasType hf) (by tc)) (by tc))
      (.let₁ (onNewest_hasType hf) (by tc))
  have r6 : Eqv pe Γ₀ (Γ5.snoc Y')
      (.let₁ (.pair (.bv 0) (.bv 3)) (.pair (.bv 3) (.bv 0)) : Tm Empty Φ 6)
      (.pair (.bv 2) (.pair (.bv 0) (.bv 3))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (by tc) (by tc)
  have r36 := r3.trans ((LocallyNameless.Equiv.let₁ r4 (.refl (by tc))).trans
    (r5.trans (LocallyNameless.Equiv.let₁ (.refl (onNewest_hasType hf)) r6)))
  exact lhs.trans ((r1.trans (LocallyNameless.Equiv.let₂ (.refl .bv)
    (r2.trans (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1))) r36)))).symm)

/-- Associator-inverse naturality in the right argument, at the term level. -/
theorem assocInv_natural_right {X Y Z Z' : τ} {f : Tm Empty Φ 1}
    (hf : HasType Φ Γ₀ (.snoc .nil Z) f Z') :
    Eqv pe Γ₀ (.snoc .nil (product X (product Y Z)))
      (.let₁ (leftTm (leftTm f)) (Tm.underBinder assocInvTm))
      (.let₁ assocInvTm (Tm.underBinder (leftTm f))) (product (product X Y) Z') := by
  rw [WhiskerProofs.underBinder_eq_onNewest, WhiskerProofs.underBinder_eq_onNewest]
  let T := product (product X Y) Z'
  let Γ1 := BoundCtx.nil.snoc (product X (product Y Z))
  let Γ3 := (Γ1.snoc X).snoc (product Y Z)
  let Γ5 := (Γ3.snoc Y).snoc Z
  -- left side
  have l1 : Eqv pe Γ₀ Γ1 (.let₁ (leftTm (leftTm f)) (onNewest assocInvTm))
      (.let₂ (.bv 0) (.let₁ (leftBody (leftTm f)) (onNewest assocInvTm))) T :=
    WhiskerProofs.after_destructuring pe .bv (leftBody_hasType (leftTm_hasType hf))
      assocInvTm_hasType
  have l2 : Eqv pe Γ₀ Γ3 (.let₁ (leftBody (leftTm f)) (onNewest assocInvTm))
      (.let₁ (onNewest (leftTm f)) (.let₁ (.pair (.bv 2) (.bv 0)) (onNewest assocInvTm))) T := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (leftBody_hasType (Z := X) (leftTm_hasType (Z := Y) hf))
        (onNewest_hasType (β := Γ3) assocInvTm_hasType))
      (.let₁ (onNewest_hasType (leftTm_hasType hf))
        (.let₁ (.pair (.bv (ι := 2)) .bv)
          (HasType.underBinder (onNewest_hasType assocInvTm_hasType))))
    rwa [WhiskerProofs.underBinder_onNewest] at e
  have l3a : Eqv pe Γ₀ (Γ3.snoc (product Y Z'))
      (.let₁ (.pair (.bv 2) (.bv 0)) (onNewest assocInvTm) : Tm Empty Φ 4)
      (.let₂ (.pair (.bv 2) (.bv 0)) (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (.pair (.bv (ι := 2)) .bv)
      (onNewest_hasType assocInvTm_hasType)) (by tc)
  have l3b : Eqv pe Γ₀ (Γ3.snoc (product Y Z'))
      (.let₂ (.pair (.bv 2) (.bv 0)) (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))
        : Tm Empty Φ 4)
      (.let₂ (.bv 0) (.pair (.pair (.bv 4) (.bv 1)) (.bv 0))) T :=
    pair_subst pe (A := X) (B := product Y Z') (by tc) (by tc) (by tc) .bv .bv
  have l4 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 0) (leftBody f)) (.let₂ (.bv 0) (.pair (.pair (.bv 4) (.bv 1)) (.bv 0))))
      (.let₂ (.bv 0) (.let₁ (leftBody f) (.let₂ (.bv 0) (.pair (.pair (.bv 6) (.bv 1)) (.bv 0)))))
      T :=
    .ax (.sequencing (.bindLetPair _ _ _))
      (.let₁ (.let₂ .bv (leftBody_hasType hf)) (by tc))
      (.let₂ .bv (.let₁ (leftBody_hasType hf) (by tc)))
  have l5 : Eqv pe Γ₀ Γ5
      (.let₁ (leftBody f) (.let₂ (.bv 0) (.pair (.pair (.bv 6) (.bv 1)) (.bv 0))))
      (.let₁ (onNewest f) (.let₁ (.pair (.bv 2) (.bv 0))
        (.let₂ (.bv 0) (.pair (.pair (.bv 7) (.bv 1)) (.bv 0))))) T :=
    .ax (.sequencing (.bindLet _ _ _)) (.let₁ (leftBody_hasType hf) (by tc))
      (.let₁ (onNewest_hasType hf) (by tc))
  have l6a : Eqv pe Γ₀ (Γ5.snoc Z')
      (.let₁ (.pair (.bv 2) (.bv 0)) (.let₂ (.bv 0) (.pair (.pair (.bv 7) (.bv 1)) (.bv 0)))
        : Tm Empty Φ 6)
      (.let₂ (.pair (.bv 2) (.bv 0)) (.pair (.pair (.bv 6) (.bv 1)) (.bv 0))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (by tc) (by tc)
  have l6b : Eqv pe Γ₀ (Γ5.snoc Z')
      (.let₂ (.pair (.bv 2) (.bv 0)) (.pair (.pair (.bv 6) (.bv 1)) (.bv 0)) : Tm Empty Φ 6)
      (.pair (.pair (.bv 4) (.bv 2)) (.bv 0)) T :=
    pair_subst pe (A := Y) (B := Z') (by tc) (by tc) (by tc) .bv .bv
  have lhs : Eqv pe Γ₀ Γ1 (.let₁ (leftTm (leftTm f)) (onNewest assocInvTm))
      (.let₂ (.bv 0) (.let₂ (.bv 0) (.let₁ (onNewest f) (.pair (.pair (.bv 4) (.bv 2)) (.bv 0)))))
      T := by
    refine l1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) ?_)
    refine l2.trans ?_
    refine (LocallyNameless.Equiv.let₁ (.refl (onNewest_hasType (leftTm_hasType hf)))
      (l3a.trans l3b)).trans ?_
    rw [onNewest_leftTm]
    refine l4.trans (LocallyNameless.Equiv.let₂ (.refl .bv) ?_)
    exact l5.trans (LocallyNameless.Equiv.let₁ (.refl (onNewest_hasType hf)) (l6a.trans l6b))
  -- right side
  have r1 : Eqv pe Γ₀ Γ1 (.let₁ assocInvTm (onNewest (leftTm f)))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)))
        (onNewest (leftTm f)))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) (leftTm_hasType hf)
  have r2 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))) (onNewest (leftTm f)))
      (.let₂ (.bv 0) (.let₁ (.pair (.pair (.bv 3) (.bv 1)) (.bv 0)) (onNewest (leftTm f)))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) (leftTm_hasType hf)
  have r3 := WhiskerProofs.let_left_pair pe hf
    (.pair (HasType.bv (β := Γ5) (ι := 3)) (.bv (ι := 1))) (.bv (ι := 0)) (.pair .bv .bv) .bv
  rw [Tm.bsubst_bv_eq_rename (fun _ => 0) f] at r3
  exact lhs.trans ((r1.trans (LocallyNameless.Equiv.let₂ (.refl .bv)
    (r2.trans (LocallyNameless.Equiv.let₂ (.refl .bv) r3)))).symm)

/-- The triangle identity, at the term level. -/
theorem triangle {X Y : τ} :
    Eqv pe Γ₀ (.snoc .nil (product (product X unit) Y))
      (.let₁ (assocTm (Φ := Φ)) (Tm.underBinder (leftTm (unitLInv (Φ := Φ))))) (rightTm (unitRInv (Φ := Φ)))
      (product X Y) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := product X Y
  let Γ1 := BoundCtx.nil.snoc (product (product X unit) Y)
  let Γ3 := (Γ1.snoc (product X unit)).snoc Y
  let Γ5 := (Γ3.snoc X).snoc unit
  have l1 : Eqv pe Γ₀ Γ1 (.let₁ (assocTm (Φ := Φ)) (onNewest (leftTm (unitLInv (Φ := Φ)))))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        (onNewest (leftTm (unitLInv (Φ := Φ)))))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) (leftTm_hasType unitLInv_hasType)
  have l2 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))) (onNewest (leftTm (unitLInv (Φ := Φ)))))
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (onNewest (leftTm (unitLInv (Φ := Φ)))))) T :=
    WhiskerProofs.after_destructuring pe (.bv (ι := 1)) (by tc) (leftTm_hasType unitLInv_hasType)
  have l3 : Eqv pe Γ₀ Γ5
      (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest (leftTm (unitLInv (Φ := Φ)))))
      (.let₁ (.let₂ (.pair (.bv 0) (.bv 2)) (.bv 0)) (.pair (.bv 2) (.bv 0))) T :=
    WhiskerProofs.let_left_pair pe unitLInv_hasType
      (HasType.bv (β := Γ5) (ι := 1)) (.pair (.bv (ι := 0)) (.bv (ι := 2))) .bv (.pair .bv .bv)
  have l4 : Eqv pe Γ₀ Γ5 (.let₂ (.pair (.bv 0) (.bv 2)) (.bv 0) : Tm Empty Φ 5) (.bv 2) Y :=
    pair_subst pe (A := unit) (B := Y) (by tc) (by tc) (by tc) .bv .bv
  have l5 : Eqv pe Γ₀ Γ5 (.let₁ (.bv 2) (.pair (.bv 2) (.bv 0)) : Tm Empty Φ 5)
      (.pair (.bv 1) (.bv 2)) T :=
    .ax (.structural (.letBeta .bv)) (by tc) (by tc)
  have r1 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (.bv 1)) (.pair (.bv 0) (.bv 1)) : Tm Empty Φ 3)
      (.let₂ (.bv 1) (.let₁ (.bv 1) (.pair (.bv 0) (.bv 3)))) T :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have r2 : Eqv pe Γ₀ Γ5 (.let₁ (.bv 1) (.pair (.bv 0) (.bv 3)) : Tm Empty Φ 5)
      (.pair (.bv 1) (.bv 2)) T :=
    .ax (.structural (.letBeta .bv)) (by tc) (by tc)
  have lhs := l1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (l2.trans
    (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1)))
      (l3.trans ((LocallyNameless.Equiv.let₁ l4 (.refl (by tc))).trans l5)))))
  have rhs : Eqv pe Γ₀ Γ1 (rightTm (unitRInv (Φ := Φ))) (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 1) (.bv 2))))
      T :=
    LocallyNameless.Equiv.let₂ (.refl .bv)
      (r1.trans (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1))) r2))
  exact lhs.trans rhs.symm

/-! ## Pentagon

Every map in the pentagon is a closed pure structural term. Both sides normalize
to the full destructuring `let₂ p (let₂ x₁ (let₂ x₁ (pair a (pair b (pair c d)))))`.
-/

/-- The normal form of `α ≫ (A ◁ α)` is well typed. -/
theorem pentagonTail_hasType {A B C D : τ} :
    HasType Φ Γ₀ (.snoc .nil (product (product A (product B C)) D))
      (.let₂ (.bv 0) (.let₂ (.bv 1) (.let₂ (.bv 0)
        (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 4)))))))
      (product A (product B (product C D))) := by tc

/-- `α ≫ (A ◁ α)` in normal form. -/
theorem pentagon_tail {A B C D : τ} :
    Eqv pe Γ₀ (.snoc .nil (product (product A (product B C)) D))
      (.let₁ (assocTm (Φ := Φ)) (Tm.underBinder (leftTm assocTm)))
      (.let₂ (.bv 0) (.let₂ (.bv 1) (.let₂ (.bv 0)
        (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 4)))))))
      (product A (product B (product C D))) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := product A (product B (product C D))
  let Γ1 := BoundCtx.nil.snoc (product (product A (product B C)) D)
  let Γ3 := (Γ1.snoc (product A (product B C))).snoc D
  let Γ5 := (Γ3.snoc A).snoc (product B C)
  have m1 : Eqv pe Γ₀ Γ1 (.let₁ (assocTm (Φ := Φ)) (onNewest (leftTm assocTm)))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        (onNewest (leftTm assocTm)))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) (leftTm_hasType assocTm_hasType)
  have m2 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        (onNewest (leftTm (assocTm (Φ := Φ)))))
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (onNewest (leftTm assocTm)))) T :=
    WhiskerProofs.after_destructuring pe (.bv (ι := 1)) (by tc) (leftTm_hasType assocTm_hasType)
  have m3 : Eqv pe Γ₀ Γ5
      (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest (leftTm (assocTm (Φ := Φ)))))
      (.let₁ (.let₂ (.pair (.bv 0) (.bv 2)) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))))
        (.pair (.bv 2) (.bv 0))) T :=
    WhiskerProofs.let_left_pair pe assocTm_hasType
      (HasType.bv (β := Γ5) (ι := 1)) (.pair (.bv (ι := 0)) (.bv (ι := 2))) .bv (.pair .bv .bv)
  have m4 : Eqv pe Γ₀ Γ5
      (.let₂ (.pair (.bv 0) (.bv 2)) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        : Tm Empty Φ 5)
      (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 4)))) (product B (product C D)) :=
    pair_subst pe (A := product B C) (B := D) (by tc) (by tc) (by tc) .bv .bv
  have m5 : Eqv pe Γ₀ Γ5
      (.let₁ (.let₂ (.bv 0) (.pair (.bv 1) (.pair (.bv 0) (.bv 4)))) (.pair (.bv 2) (.bv 0))
        : Tm Empty Φ 5)
      (.let₂ (.bv 0) (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 4))) (.pair (.bv 4) (.bv 0)))) T :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have m6 : Eqv pe Γ₀ ((Γ5.snoc B).snoc C)
      (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 4))) (.pair (.bv 4) (.bv 0)) : Tm Empty Φ 7)
      (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 4)))) T :=
    .ax (.structural (.letBeta (.pair .bv (.pair .bv .bv)))) (by tc) (by tc)
  exact m1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (m2.trans
    (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1))) (m3.trans
      ((LocallyNameless.Equiv.let₁ m4 (.refl (by tc))).trans
        (m5.trans (LocallyNameless.Equiv.let₂ (.refl .bv) m6)))))))

/-- `(α ▷ D) ≫ (α ≫ A ◁ α)` in normal form. -/
theorem pentagon_left {A B C D : τ} :
    Eqv pe Γ₀ (.snoc .nil (product (product (product A B) C) D))
      (.let₁ (rightTm (assocTm (Φ := Φ))) (Tm.underBinder
        (.let₂ (.bv 0) (.let₂ (.bv 1) (.let₂ (.bv 0)
          (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 4)))))))))
      (.let₂ (.bv 0) (.let₂ (.bv 1) (.let₂ (.bv 1)
        (.pair (.bv 1) (.pair (.bv 0) (.pair (.bv 2) (.bv 4)))))))
      (product A (product B (product C D))) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := product A (product B (product C D))
  let NM : Tm Empty Φ 1 := .let₂ (.bv 0) (.let₂ (.bv 1) (.let₂ (.bv 0)
    (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 4))))))
  have hNM : HasType Φ Γ₀ (.snoc .nil (product (product A (product B C)) D)) NM T := by tc
  let Γ1 := BoundCtx.nil.snoc (product (product (product A B) C) D)
  let Γ3 := (Γ1.snoc (product (product A B) C)).snoc D
  let Γ5 := (Γ3.snoc (product A B)).snoc C
  let Γ7 := (Γ5.snoc A).snoc B
  have p1 : Eqv pe Γ₀ Γ1 (.let₁ (rightTm (assocTm (Φ := Φ))) (onNewest NM))
      (.let₂ (.bv 0) (.let₁ (rightBody assocTm) (onNewest NM))) T :=
    WhiskerProofs.after_destructuring pe .bv (rightBody_hasType assocTm_hasType) hNM
  have p2 : Eqv pe Γ₀ Γ3 (.let₁ (rightBody (assocTm (Φ := Φ))) (onNewest NM))
      (.let₁ (onSecond assocTm) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest NM))) T := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (rightBody_hasType (Z := D) (assocTm_hasType (X := A) (Y := B) (Z := C)))
        (onNewest_hasType (β := Γ3) hNM))
      (.let₁ (onSecond_hasType assocTm_hasType)
        (.let₁ (.pair .bv (.bv (ι := 1))) (HasType.underBinder (onNewest_hasType hNM))))
    rwa [WhiskerProofs.underBinder_onNewest] at e
  have p3 : Eqv pe Γ₀ (Γ3.snoc (product A (product B C)))
      (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest NM) : Tm Empty Φ 4)
      (.let₂ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 1) (.let₂ (.bv 0)
        (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 4))))))) T :=
    .ax (.structural (.letBeta (.pair .bv .bv)))
      (.let₁ (.pair .bv (.bv (ι := 1))) (onNewest_hasType hNM)) (by tc)
  have p4 : Eqv pe Γ₀ (Γ3.snoc (product A (product B C)))
      (.let₂ (.pair (.bv 0) (.bv 1)) (.let₂ (.bv 1) (.let₂ (.bv 0)
        (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 4)))))) : Tm Empty Φ 4)
      (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 5)))))) T :=
    pair_subst pe (A := product A (product B C)) (B := D) (by tc) (by tc) (by tc) .bv .bv
  have p5 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))))
        (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 5))))))
        : Tm Empty Φ 3)
      (.let₂ (.bv 1) (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 7)))))))) T :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have p6 : Eqv pe Γ₀ Γ5
      (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 7))))))
        : Tm Empty Φ 5)
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 9)))))))) T :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have p7 : Eqv pe Γ₀ Γ7
      (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (.let₂ (.bv 0) (.let₂ (.bv 0) (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 9))))))
        : Tm Empty Φ 7)
      (.let₂ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (.let₂ (.bv 0) (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 8)))))) T :=
    .ax (.structural (.letBeta (.pair .bv (.pair .bv .bv)))) (by tc) (by tc)
  have p8 : Eqv pe Γ₀ Γ7
      (.let₂ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (.let₂ (.bv 0) (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 8))))) : Tm Empty Φ 7)
      (.let₂ (.pair (.bv 0) (.bv 2)) (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 6))))) T :=
    pair_subst pe (A := A) (B := product B C) (by tc) (by tc) (by tc) .bv (.pair .bv .bv)
  have p9 : Eqv pe Γ₀ Γ7
      (.let₂ (.pair (.bv 0) (.bv 2)) (.pair (.bv 3) (.pair (.bv 1) (.pair (.bv 0) (.bv 6))))
        : Tm Empty Φ 7)
      (.pair (.bv 1) (.pair (.bv 0) (.pair (.bv 2) (.bv 4)))) T :=
    pair_subst pe (A := B) (B := C) (by tc) (by tc) (by tc) .bv .bv
  exact p1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (p2.trans
    ((LocallyNameless.Equiv.let₁ (.refl (onSecond_hasType assocTm_hasType)) (p3.trans p4)).trans
      (p5.trans (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1)))
        (p6.trans (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1)))
          (p7.trans (p8.trans p9)))))))))

/-- `α ≫ α` in normal form. -/
theorem pentagon_right {A B C D : τ} :
    Eqv pe Γ₀ (.snoc .nil (product (product (product A B) C) D))
      (.let₁ (assocTm (Φ := Φ)) (Tm.underBinder assocTm))
      (.let₂ (.bv 0) (.let₂ (.bv 1) (.let₂ (.bv 1)
        (.pair (.bv 1) (.pair (.bv 0) (.pair (.bv 2) (.bv 4)))))))
      (product A (product B (product C D))) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  let T := product A (product B (product C D))
  let Γ1 := BoundCtx.nil.snoc (product (product (product A B) C) D)
  let Γ3 := (Γ1.snoc (product (product A B) C)).snoc D
  let Γ5 := (Γ3.snoc (product A B)).snoc C
  have q1 : Eqv pe Γ₀ Γ1 (.let₁ (assocTm (Φ := Φ)) (onNewest assocTm))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
        (onNewest assocTm))) T :=
    WhiskerProofs.after_destructuring pe .bv (by tc) assocTm_hasType
  have q2 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))) (onNewest (assocTm (Φ := Φ))))
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest assocTm))) T :=
    WhiskerProofs.after_destructuring pe (.bv (ι := 1)) (by tc) assocTm_hasType
  have q3 : Eqv pe Γ₀ Γ5
      (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest (assocTm (Φ := Φ))))
      (.let₂ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))) T :=
    .ax (.structural (.letBeta (.pair .bv (.pair .bv .bv))))
      (.let₁ (by tc) (onNewest_hasType assocTm_hasType)) (by tc)
  have q4 : Eqv pe Γ₀ Γ5
      (.let₂ (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
        (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))) : Tm Empty Φ 5)
      (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.pair (.bv 2) (.bv 4))))) T :=
    pair_subst pe (A := product A B) (B := product C D) (by tc) (by tc) (by tc) .bv (.pair .bv .bv)
  exact q1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (q2.trans
    (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1))) (q3.trans q4))))

end Silmaril.Isotope.LetCase.Syntactic.AssociatorProofs
