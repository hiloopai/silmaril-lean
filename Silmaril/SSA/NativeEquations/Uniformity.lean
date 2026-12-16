module

public import Silmaril.SSA.NativeEquations.Exits
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Normalization.Thms
import Silmaril.Proofs.SSA.NativeEquations.Uniformity

/-! # Transporting a strict uniformity square to a pure representative -/

public section

namespace SSA.NativeEquations

variable {S : Sig} {Γ L K : Ctx S} {A A' B : S.Ty}

/-- Uniformity at arbitrary fixed exits. Both paths sequence the state change
strictly. The map may use effects in syntax if it equals a pure term. -/
theorem inherited_uniformity (x : Var L B) (y : Var K (.sum B A'))
    (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A))
    (b' : Tm S .imp (A' :: Γ) (.sum B A')) (h : Tm S .imp (A :: Γ) A')
    (pure : ∃ v : Tm S .pure (A :: Γ) A', Eqv h v.up)
    (square : Rgn.Eqv (send y (.case b (.inl (.var .z)) (.inr h.wk₁)))
      (send y (.let_ h b'.wk₁))) :
    Rgn.Eqv (send x (.iter a b)) (send x (.iter (.let_ a h) b')) :=
  Proofs.inherited_uniformity x y a b b' h pure square

end SSA.NativeEquations

namespace SSA.NativeEquations.Native

open Silmaril Silmaril.Isotope Silmaril.Isotope.LetIter.LocallyNameless
open Silmaril.Isotope.LetIter

universe u v w r

variable {ν : Type u} [DecidableEq ν] {Φ : Type v} {τ : Type w} [TypeFormers τ] [HasTy Φ τ]
  {ε : Type r} [HasEff Φ ε] {pe : ε} {Γ : Isotope.Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
  {A A' B : τ} {a : LocallyNameless.Tm ν Φ n} {h b b' : LocallyNameless.Tm ν Φ (n + 1)}

/-- Strict uniformity with a pure representative in historical LetIter. -/
theorem exact_uniformity
    (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ (β.snoc A) b (coprod B A))
    (hb' : HasType Φ Γ (β.snoc A') b' (coprod B A'))
    (pure : ∃ v, Pure pe v ∧ Equiv pe Γ (β.snoc A) h v A')
    (square : Equiv pe Γ (β.snoc A) (.case b (.inl (.bv 0)) (.inr h.underBinder))
      (.let₁ h b'.underBinder) (coprod B A')) :
    Equiv pe Γ β (.iter a b) (.iter (.let₁ a h) b') B :=
  Proofs.Native.exact_uniformity ha hb hb' pure square

/-- The representative and the square may both use abort sequencing. -/
theorem repaired_uniformity
    (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ (β.snoc A) b (coprod B A))
    (hb' : HasType Φ Γ (β.snoc A') b' (coprod B A'))
    (pure : ∃ v, Pure pe v ∧ AbortEquiv pe Γ (β.snoc A) h v A')
    (square : AbortEquiv pe Γ (β.snoc A) (.case b (.inl (.bv 0)) (.inr h.underBinder))
      (.let₁ h b'.underBinder) (coprod B A')) :
    AbortEquiv pe Γ β (.iter a b) (.iter (.let₁ a h) b') B :=
  Proofs.Native.repaired_uniformity ha hb hb' pure square

end SSA.NativeEquations.Native
