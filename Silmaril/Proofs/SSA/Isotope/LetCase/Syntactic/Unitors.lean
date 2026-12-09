module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Unitors.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Whisker

/-! # Proofs: native unitors -/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.UnitorProofs

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm Pure)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- A pure term of unit type is the unit value. -/
theorem unit_eq {n : Nat} {β : BoundCtx τ n} {a : Tm Empty Φ n}
    (ha : HasType Φ Γ₀ β a (unit : τ)) (hp : Pure pe a) :
    Eqv pe Γ₀ β a .unit (unit : τ) :=
  (LocallyNameless.Equiv.symm (.ax (.structural (.unitEta a)) (.let₁ ha .unit) ha)).trans
    (.ax (.structural (.letBeta hp)) (.let₁ ha .unit) (HasType.instantiate .unit ha))

theorem unitL_unitLInv {X : τ} :
    Eqv pe Γ₀ (.snoc .nil X) (.let₁ (unitL (Φ := Φ)) (Tm.underBinder unitLInv)) (.bv 0) X := by
  have e1 : Eqv pe Γ₀ (.snoc .nil X) (.let₁ (unitL (Φ := Φ)) (Tm.underBinder unitLInv))
      (.let₂ unitL (.bv 0)) X :=
    .ax (.structural (.letBeta (.pair .unit .bv))) (.let₁ unitL_hasType (.let₂ .bv .bv))
      (.let₂ unitL_hasType .bv)
  have e2 : Eqv pe Γ₀ (.snoc .nil X) (.let₂ (unitL (Φ := Φ)) (.bv 0))
      (.let₁ .unit (.let₁ (.bv 1) (.bv 0))) X :=
    .ax (.structural (.pairBeta _ _ _)) (.let₂ unitL_hasType .bv)
      (.let₁ .unit (.let₁ (.bv (ι := 1)) .bv))
  have e3 : Eqv pe Γ₀ (.snoc .nil X) (.let₁ (.unit : Tm Empty Φ 1) (.let₁ (.bv 1) (.bv 0)))
      (.let₁ .unit (.bv 1)) X :=
    .let₁ (.refl .unit) (.ax (.structural (.letEta _)) (.let₁ (.bv (ι := 1)) .bv) (.bv (ι := 1)))
  have e4 : Eqv pe Γ₀ (.snoc .nil X) (.let₁ (.unit : Tm Empty Φ 1) (.bv 1)) (.bv 0) X :=
    .ax (.structural (.letBeta .unit)) (.let₁ .unit (.bv (ι := 1))) .bv
  exact e1.trans (e2.trans (e3.trans e4))

theorem unitLInv_unitL {X : τ} :
    Eqv pe Γ₀ (.snoc .nil (product unit X)) (.let₁ (unitLInv (Φ := Φ)) (Tm.underBinder unitL))
      (.bv 0) (product unit X) := by
  have e1 : Eqv pe Γ₀ (.snoc .nil (product unit X)) (.let₁ (unitLInv (Φ := Φ)) (Tm.underBinder unitL))
      (.let₂ (.bv 0) (.let₁ (.bv 0) (.pair .unit (.bv 0)))) (product unit X) :=
    .ax (.sequencing (.bindLetPair _ _ _)) (.let₁ unitLInv_hasType (.pair .unit .bv))
      (.let₂ .bv (.let₁ .bv (.pair .unit .bv)))
  have e2 : Eqv pe Γ₀ (.snoc (.snoc (.snoc .nil (product unit X)) unit) X)
      (.let₁ (.bv 0 : Tm Empty Φ 3) (.pair .unit (.bv 0))) (.pair .unit (.bv 0)) (product unit X) :=
    .ax (.structural (.letBeta .bv)) (.let₁ .bv (.pair .unit .bv)) (.pair .unit .bv)
  have e3 : Eqv pe Γ₀ (.snoc (.snoc (.snoc .nil (product unit X)) unit) X)
      (.pair .unit (.bv 0) : Tm Empty Φ 3) (.pair (.bv 1) (.bv 0)) (product unit X) :=
    .pair (LocallyNameless.Equiv.symm (unit_eq pe (.bv (ι := 1)) .bv)) (.refl .bv)
  have e4 : Eqv pe Γ₀ (.snoc .nil (product unit X)) (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0)) : Tm Empty Φ 1)
      (.bv 0) (product unit X) :=
    .ax (.structural (.pairEta _)) (.let₂ .bv (.pair (.bv (ι := 1)) .bv)) .bv
  exact e1.trans ((LocallyNameless.Equiv.let₂ (.refl .bv) (e2.trans e3)).trans e4)

theorem unitR_unitRInv {X : τ} :
    Eqv pe Γ₀ (.snoc .nil X) (.let₁ (unitR (Φ := Φ)) (Tm.underBinder unitRInv)) (.bv 0) X := by
  have e1 : Eqv pe Γ₀ (.snoc .nil X) (.let₁ (unitR (Φ := Φ)) (Tm.underBinder unitRInv))
      (.let₂ unitR (.bv 1)) X :=
    .ax (.structural (.letBeta (.pair .bv .unit))) (.let₁ unitR_hasType (.let₂ .bv (.bv (ι := 1))))
      (.let₂ unitR_hasType (.bv (ι := 1)))
  have e2 : Eqv pe Γ₀ (.snoc .nil X) (.let₂ (unitR (Φ := Φ)) (.bv 1))
      (.let₁ (.bv 0) (.let₁ .unit (.bv 1))) X :=
    .ax (.structural (.pairBeta _ _ _)) (.let₂ unitR_hasType (.bv (ι := 1)))
      (.let₁ .bv (.let₁ .unit (.bv (ι := 1))))
  have e3 : Eqv pe Γ₀ (.snoc .nil X) (.let₁ (.bv 0 : Tm Empty Φ 1) (.let₁ .unit (.bv 1)))
      (.let₁ (.bv 0) (.bv 0)) X :=
    .let₁ (.refl .bv) (.ax (.structural (.letBeta .unit)) (.let₁ .unit (.bv (ι := 1))) .bv)
  have e4 : Eqv pe Γ₀ (.snoc .nil X) (.let₁ (.bv 0 : Tm Empty Φ 1) (.bv 0)) (.bv 0) X :=
    .ax (.structural (.letEta _)) (.let₁ .bv .bv) .bv
  exact e1.trans (e2.trans (e3.trans e4))

theorem unitRInv_unitR {X : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X unit)) (.let₁ (unitRInv (Φ := Φ)) (Tm.underBinder unitR))
      (.bv 0) (product X unit) := by
  have e1 : Eqv pe Γ₀ (.snoc .nil (product X unit)) (.let₁ (unitRInv (Φ := Φ)) (Tm.underBinder unitR))
      (.let₂ (.bv 0) (.let₁ (.bv 1) (.pair (.bv 0) .unit))) (product X unit) :=
    .ax (.sequencing (.bindLetPair _ _ _)) (.let₁ unitRInv_hasType (.pair .bv .unit))
      (.let₂ .bv (.let₁ (.bv (ι := 1)) (.pair .bv .unit)))
  have e2 : Eqv pe Γ₀ (.snoc (.snoc (.snoc .nil (product X unit)) X) unit)
      (.let₁ (.bv 1 : Tm Empty Φ 3) (.pair (.bv 0) .unit)) (.pair (.bv 1) .unit) (product X unit) :=
    .ax (.structural (.letBeta .bv)) (.let₁ (.bv (ι := 1)) (.pair .bv .unit)) (.pair (.bv (ι := 1)) .unit)
  have e3 : Eqv pe Γ₀ (.snoc (.snoc (.snoc .nil (product X unit)) X) unit)
      (.pair (.bv 1) .unit : Tm Empty Φ 3) (.pair (.bv 1) (.bv 0)) (product X unit) :=
    .pair (.refl (.bv (ι := 1))) (LocallyNameless.Equiv.symm (unit_eq pe .bv .bv))
  have e4 : Eqv pe Γ₀ (.snoc .nil (product X unit)) (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0)) : Tm Empty Φ 1)
      (.bv 0) (product X unit) :=
    .ax (.structural (.pairEta _)) (.let₂ .bv (.pair (.bv (ι := 1)) .bv)) .bv
  exact e1.trans ((LocallyNameless.Equiv.let₂ (.refl .bv) (e2.trans e3)).trans e4)

theorem bsubst_bv_zero_one (f : Tm Empty Φ 1) : Tm.bsubst (fun _ => .bv 0) f = f := by
  conv_rhs => rw [← Tm.bsubst_id f]
  exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun j => j.elim0) i) f

/-- Inserting a unit on the left is natural for left whiskering. -/
theorem unitL_natural {X Y : τ} {f : Tm Empty Φ 1} (hf : HasType Φ Γ₀ (.snoc .nil X) f Y) :
    Eqv pe Γ₀ (.snoc .nil X) (.let₁ unitL (Tm.underBinder (leftTm f)))
      (.let₁ f (Tm.underBinder unitL)) (product unit Y) := by
  rw [WhiskerProofs.underBinder_eq_onNewest (leftTm f)]
  have e := WhiskerProofs.let_left_pair pe hf (.unit (β := .snoc .nil X)) (HasType.bv (ι := 0)) .unit .bv
  rw [bsubst_bv_zero_one] at e
  exact e

/-- Inserting a unit on the right is natural for right whiskering. -/
theorem unitR_natural {X Y : τ} {f : Tm Empty Φ 1} (hf : HasType Φ Γ₀ (.snoc .nil X) f Y) :
    Eqv pe Γ₀ (.snoc .nil X) (.let₁ unitR (Tm.underBinder (rightTm f)))
      (.let₁ f (Tm.underBinder unitR)) (product Y unit) := by
  rw [WhiskerProofs.underBinder_eq_onNewest (rightTm f)]
  have e := WhiskerProofs.let_right_pair pe hf (HasType.bv (ι := 0)) (.unit (β := .snoc .nil X)) .bv .unit
  rw [bsubst_bv_zero_one] at e
  exact e

end Silmaril.Isotope.LetCase.Syntactic.UnitorProofs
