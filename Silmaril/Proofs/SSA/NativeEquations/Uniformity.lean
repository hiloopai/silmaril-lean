module

public import Silmaril.SSA.NativeEquations.Exits
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Normalization.Thms

/-! # Transporting a strict uniformity square to a pure representative -/

public section

namespace SSA.NativeEquations.Proofs

variable {S : Sig} {Γ L K : Ctx S} {A A' B : S.Ty}

theorem inherited_uniformity (x : Var L B) (y : Var K (.sum B A'))
    (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A))
    (b' : Tm S .imp (A' :: Γ) (.sum B A')) (h : Tm S .imp (A :: Γ) A')
    (pure : ∃ v : Tm S .pure (A :: Γ) A', Eqv h v.up)
    (square : Rgn.Eqv (send y (.case b (.inl (.var .z)) (.inr h.wk₁)))
      (send y (.let_ h b'.wk₁))) :
    Rgn.Eqv (send x (.iter a b)) (send x (.iter (.let_ a h) b')) := by
  obtain ⟨v, hv⟩ := pure
  have left := Eqv.case_congr (.refl b) (.refl (.inl (.var .z))) (.inr_congr hv.wk₁)
  have right := (Eqv.let_congr hv (.refl b'.wk₁)).trans (Eqv.let_pure_wk₁ v b')
  have key := Eqv.unif a v b b' (left.symm.trans (((send_iff y).mp square).trans right))
  exact (send_iff x).mpr (key.trans (.iter_congr (.let_congr (.refl a) hv.symm) (.refl b')))

end SSA.NativeEquations.Proofs

namespace SSA.NativeEquations.Proofs.Native

open Silmaril Silmaril.Isotope Silmaril.Isotope.LetIter.LocallyNameless
open Silmaril.Isotope.LetIter

universe u v w r

variable {ν : Type u} [DecidableEq ν] {Φ : Type v} {τ : Type w} [TypeFormers τ] [HasTy Φ τ]
  {ε : Type r} [HasEff Φ ε] {pe : ε} {Γ : Isotope.Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
  {A A' B : τ} {a : LocallyNameless.Tm ν Φ n} {h b b' : LocallyNameless.Tm ν Φ (n + 1)}

theorem exact_uniformity
    (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ (β.snoc A) b (coprod B A))
    (hb' : HasType Φ Γ (β.snoc A') b' (coprod B A'))
    (pure : ∃ v, Pure pe v ∧ Equiv pe Γ (β.snoc A) h v A')
    (square : Equiv pe Γ (β.snoc A) (.case b (.inl (.bv 0)) (.inr h.underBinder))
      (.let₁ h b'.underBinder) (coprod B A')) :
    Equiv pe Γ β (.iter a b) (.iter (.let₁ a h) b') B := by
  obtain ⟨v, hp, hv⟩ := pure
  have left := Equiv.case (.refl hb) (.refl (.inl (HasType.bv (ι := 0)))) (.inr hv.underBinder)
  have right := (Equiv.let₁ hv (.refl hb'.underBinder)).trans
    (Equiv.letBeta hp hv.hasType.2 hb'.underBinder)
  have key := Equiv.uniformity ha hv.hasType.2 hp hb hb' (left.symm.trans (square.trans right))
  exact key.trans (.iter (.let₁ (.refl ha) hv.symm) (.refl hb'))

open AbortNormalization

theorem repaired_uniformity
    (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ (β.snoc A) b (coprod B A))
    (hb' : HasType Φ Γ (β.snoc A') b' (coprod B A'))
    (pure : ∃ v, Pure pe v ∧ AbortEquiv pe Γ (β.snoc A) h v A')
    (square : AbortEquiv pe Γ (β.snoc A) (.case b (.inl (.bv 0)) (.inr h.underBinder))
      (.let₁ h b'.underBinder) (coprod B A')) :
    AbortEquiv pe Γ β (.iter a b) (.iter (.let₁ a h) b') B := by
  obtain ⟨v, hp, hv⟩ := pure
  apply (repaired_iff_sequenceAborts_exact (.iter ha hb) (.iter (.let₁ ha hv.hasType.1) hb')).mpr
  apply exact_uniformity (sequenceAborts_typing ha) (sequenceAborts_typing hb)
    (sequenceAborts_typing hb') ⟨_, sequenceAborts_pure hp, sequenceAborts_repaired hv⟩
  simpa only [sequenceAborts, LocallyNameless.Tm.underBinder, sequenceAborts_rename]
    using sequenceAborts_repaired square

end SSA.NativeEquations.Proofs.Native
