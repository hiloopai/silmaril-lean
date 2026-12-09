module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam

/-! # Proofs: the one-register packet retracts onto its register -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

/-- A unit-typed variable is `()`. -/
theorem unit_eq_bv {m : Nat} {β : BoundCtx (Ty α) m} {i : Fin m} (hi : β.get i = Silmaril.unit) :
    Equiv pe Γ₀ β (.unit : ITm Empty Φ m) (.bv i) Silmaril.unit := by
  have hx : HasType Φ Γ₀ β (.bv i) Silmaril.unit := hi ▸ .bv
  have e₁ := Equiv.unitEta (pureEff := pe) hx
  have e₂ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv i : ITm Empty Φ m)) hx
    (.unit : HasType Φ Γ₀ (β.snoc Silmaril.unit) (.unit : ITm Empty Φ (m + 1)) Silmaril.unit)
  exact e₂.symm.trans e₁

/-- The packet's context and its destructured contexts. -/
abbrev pctx₀ (T : Ty α) : BoundCtx (Ty α) 1 := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packTy T)
abbrev pctx₁ (T : Ty α) : BoundCtx (Ty α) 3 := ((pctx₀ T).snoc .unit).snoc (.product T .unit)
abbrev pctx₂ (T : Ty α) : BoundCtx (Ty α) 5 := ((pctx₁ T).snoc T).snoc .unit

variable (T : Ty α)

/-- **The packet retraction**: decoding the encoded packet is the packet. -/
theorem packRet :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packTy T))
      (Morphism.CaseIter.embed (.let₁ (packEnc : LetCase.LocallyNameless.Tm Empty Φ 1) (atTop packDec)))
      (.bv 0) (packTy T) := by
  show Equiv pe Γ₀ (pctx₀ T)
    (.let₁ (.let₂ (.bv 0) (.let₂ (.bv 0) (.bv 1))) (.pair .unit (.pair (.bv 0) .unit))) (.bv 0) (packTy T)
  -- contexts
  have hp : HasType Φ Γ₀ (pctx₀ T) (.bv 0 : ITm Empty Φ 1) (packTy T) := .bv
  have hq : HasType Φ Γ₀ (pctx₁ T) (.bv 0 : ITm Empty Φ 3) (Ty.product T .unit) := .bv
  have ht₂ : HasType Φ Γ₀ (pctx₂ T) (.bv 1 : ITm Empty Φ 5) T := .bv
  have hd : ∀ {m : Nat} {γ : BoundCtx (Ty α) m},
      HasType Φ Γ₀ (γ.snoc T) (.pair .unit (.pair (.bv 0) .unit) : ITm Empty Φ (m + 1)) (packTy T) :=
    .pair .unit (.pair .bv .unit)
  -- outer commuting conversion
  have hc : HasType Φ Γ₀ (pctx₁ T) (.let₂ (.bv 0) (.bv 1) : ITm Empty Φ 3) T := .let₂ hq ht₂
  have E1 := Equiv.bindLetPair (pureEff := pe) hp hc hd
  -- inner commuting conversion
  have E2 := Equiv.bindLetPair (pureEff := pe) hq ht₂ hd
  -- substitute the register
  have E3 := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 1 : ITm Empty Φ 5)) ht₂ hd
  -- the units are the bound unit variables
  have E4 : Equiv pe Γ₀ (pctx₂ T)
      (.pair .unit (.pair (.bv 1) .unit) : ITm Empty Φ 5) (.pair (.bv 3) (.pair (.bv 1) (.bv 0))) (packTy T) :=
    .pair (unit_eq_bv (i := 3) rfl) (.pair (.refl ht₂) (unit_eq_bv (i := 0) rfl))
  -- rebuild the pair `(u, q)` inside the inner destructuring
  have hu : HasType Φ Γ₀ (pctx₁ T) (.bv 1 : ITm Empty Φ 3) Silmaril.unit := .bv
  have hX : HasType Φ Γ₀ (pctx₁ T) (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0)) : ITm Empty Φ 3)
      (Ty.product T .unit) := .let₂ hq (.pair .bv .bv)
  have a₁ : Equiv pe Γ₀ (pctx₁ T) (.pair (.bv 1) (.bv 0) : ITm Empty Φ 3)
      (.pair (.bv 1) (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0)))) (packTy T) :=
    .pair (.refl hu) (Equiv.pairEta hq).symm
  have hdd : HasType Φ Γ₀ ((pctx₁ T).snoc (Ty.product T .unit)) (.pair (.bv 2) (.bv 0) : ITm Empty Φ 4)
      (packTy T) := .pair .bv .bv
  have a₂ := Equiv.letBeta (pureEff := pe) (.let₂ .bv (.pair .bv .bv) :
    Pure pe (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0)) : ITm Empty Φ 3)) hX hdd
  have a₃ := Equiv.bindLetPair (pureEff := pe) hq
    (.pair .bv .bv : HasType Φ Γ₀ (pctx₂ T) (.pair (.bv 1) (.bv 0) : ITm Empty Φ 5)
      (Ty.product T .unit)) hdd
  have hc₄ : HasType Φ Γ₀ (pctx₂ T) (.pair (.bv 1) (.bv 0) : ITm Empty Φ 5)
      (Ty.product T .unit) := .pair .bv .bv
  have a₄ := Equiv.letBeta (pureEff := pe) (.pair .bv .bv : Pure pe (.pair (.bv 1) (.bv 0) : ITm Empty Φ 5)) hc₄
    (.pair .bv .bv : HasType Φ Γ₀ ((pctx₂ T).snoc (Ty.product T .unit))
      (.pair (.bv 4) (.bv 0) : ITm Empty Φ 6) (packTy T))
  have E5 : Equiv pe Γ₀ (pctx₁ T) (.pair (.bv 1) (.bv 0) : ITm Empty Φ 3)
      (.let₂ (.bv 0) (.pair (.bv 3) (.pair (.bv 1) (.bv 0)))) (packTy T) :=
    a₁.trans (a₂.symm.trans (a₃.trans (.let₂ (.refl hq) a₄)))
  have inner : Equiv pe Γ₀ (pctx₁ T)
      (.let₁ (.let₂ (.bv 0) (.bv 1)) (.pair .unit (.pair (.bv 0) .unit)) : ITm Empty Φ 3)
      (.pair (.bv 1) (.bv 0)) (packTy T) :=
    E2.trans ((Equiv.let₂ (.refl hq) (E3.trans E4)).trans E5.symm)
  exact E1.trans ((Equiv.let₂ (.refl hp) inner).trans (Equiv.pairEta hp))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
