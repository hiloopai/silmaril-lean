module

public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.Sound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Conc.EqSound

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/EqSound.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Es : EffSem I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)

include hE hI hW1 hL hSg hG

theorem CEq.sound (E : Bool → EqSem T) (hA1 : 𝓔.NoAcquire1) (hLaw : ∀ b, Vff77e904.SC.EqSem.Sat (E b) Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) (hDet : ∀ b, (E b).DetSound Es) (hU : ∀ b, (E b).Unif)
    {j : CEqJ T} (h : CDerOn Sg.lift 𝓔 Ax CRule.EqEffFalse (Vff77e904.Ref.CEqJ.judg b j)) : j.Holds (E b) := by
  cases j <;> exact CDer.sound_seg hE hI hW1 hL hSg hG E hA1 hLaw hK hDet hU h

theorem CEq.sound_inner (E : EqSem T) (hA1 : 𝓔.NoAcquire1) (hLaw : Vff77e904.SC.EqSem.Sat E Es 𝓔 Ax false)
    (hK : E.KeepsEff Es)
    (hDet : E.DetSound Es) (hU : E.Unif) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax CRule.EqEffFalse (Vff77e904.Ref.CEqJ.judg false j)) :
    j.Holds E := by
  cases j <;> exact CDer.sound_inner_seg hE hI hW1 hL hSg hG E hA1 hLaw hK hDet hU h

theorem CDerOn.eq_sound_of (E : EqSem T) (hLaw : Vff77e904.SC.EqSem.Sat E Es 𝓔 Ax b) {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → E.KeepsEff Es)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R false .det ∨ R b .det → E.DetSound Es)
    (hU : R false .fixUnif ∨ R b .fixUnif → E.Unif)
    (hUN : R false .fixUnifN ∨ R b .fixUnifN → E.UnifN) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Vff77e904.Ref.CEqJ.judg b j)) : j.Holds E :=
  CDerOn.proof_eq_sound_of hE hI hW1 hL hSg hG E hLaw hA1 hK hEE hDet hU hUN h

theorem CDerOn.eq_sound (E : EqSem T) (hLaw : Vff77e904.SC.EqSem.Sat E Es 𝓔 Ax b) {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    (hDet : R false .det ∨ R b .det → E.DetSound Es)
    (hU : R false .fixUnif ∨ R b .fixUnif → E.Unif)
    (hUN : R false .fixUnifN ∨ R b .fixUnifN → E.UnifN) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Vff77e904.Ref.CEqJ.judg b j)) : j.Holds E :=
  CDerOn.eq_sound_of hE hI hW1 hL hSg hG E hLaw hA1 (fun h => (h.elim (hR _) (hR' _)).elim)
    ⟨hR _, hR' _⟩ hDet hU hUN h

variable {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

theorem CDerOn.eq_valid {R : Bool → CRule → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P :=
  (CDerOn.valid_seg hE hI hW1 hL hSg hG hA1 hR hR' h).1

theorem CDerOn.eq_valid_lab {R : Bool → CRule → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {t t' : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqLab b L t t' M)) : CValidLab L t M ∧ CValidLab L t' M :=
  (CDerOn.valid_seg hE hI hW1 hL hSg hG hA1 hR hR' h).1

theorem CEq.valid (E₀ : EqSem T) (hA1 : 𝓔.NoAcquire1) (hLaw : Vff77e904.SC.EqSem.Sat E₀ Es 𝓔 Ax false)
    (hK : E₀.KeepsEff Es) (hDet : E₀.DetSound Es) (hU : E₀.Unif) {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}
    (h : CDerOn Sg.lift 𝓔 Ax CRule.EqEffFalse (.eqReg b L r r' P)) : CValidReg L r P ∧ CValidReg L r' P :=
  (CDer.valid_seg hE hI hW1 hL hSg hG E₀ hA1 hLaw hK hDet hU h).1

theorem CEq.valid_lab (E₀ : EqSem T) (hA1 : 𝓔.NoAcquire1) (hLaw : Vff77e904.SC.EqSem.Sat E₀ Es 𝓔 Ax false)
    (hK : E₀.KeepsEff Es) (hDet : E₀.DetSound Es) (hU : E₀.Unif) {t t' : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax CRule.EqEffFalse (.eqLab b L t t' M)) : CValidLab L t M ∧ CValidLab L t' M :=
  (CDer.valid_seg hE hI hW1 hL hSg hG E₀ hA1 hLaw hK hDet hU h).1

end SSA.V029ee33c.Ref
