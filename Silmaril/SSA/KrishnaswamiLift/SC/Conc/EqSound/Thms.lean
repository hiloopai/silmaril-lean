module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.Rules.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/EqSound.lean`
at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. See `NOTICES/KrishnaswamiSSA`.

His statements use the partial read-only rule. Silmaril obtains them
from his preceding results by inclusion of the revised derivations.
-/

public section

namespace SSA.V2cf150ea

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Es : EffSem I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)

include hE hI hW1 hL hSg hG

/-- **(T2)**: a derived equation with the flag `b` holds of `E b`, if each `E b` satisfies the laws at
`b` and `E false` keeps the predicates of effects: both sides are valid, and at each part of the
precondition, for every environment, their denotations are related. -/
theorem CEq.sound (E : Bool → EqSem T) (hA1 : 𝓔.NoAcquire1) (hLaw : ∀ b, Vff77e904.SC.EqSem.Sat (E b) Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) (hDet : ∀ b, (E b).DetSound Es) (hU : ∀ b, (E b).Unif)
    {j : CEqJ T} (h : CEq Sg.lift 𝓔 Ax b j) : j.Holds (E b) :=
  Vff77e904.Ref.CEq.sound hE hI hW1 hL hSg hG E hA1 hLaw hK hDet hU (CEq.toPrevious h)

/-- An equation derived without a law of threads holds of every `E` that satisfies the laws
that are not laws of threads and keeps the predicates of effects: of the inner equality `≈` of
(D12). -/
theorem CEq.sound_inner (E : EqSem T) (hA1 : 𝓔.NoAcquire1) (hLaw : Vff77e904.SC.EqSem.Sat E Es 𝓔 Ax false)
    (hK : E.KeepsEff Es)
    (hDet : E.DetSound Es) (hU : E.Unif) {j : CEqJ T} (h : CEq Sg.lift 𝓔 Ax false j) :
    j.Holds E :=
  Vff77e904.Ref.CEq.sound_inner hE hI hW1 hL hSg hG E hA1 hLaw hK hDet hU (CEq.toPrevious h)

/-- Interpret a restricted equation with one equality at both flags. Effect preservation
is required if an inner equation-to-effect rule is enabled. -/
theorem CDerOn.eq_sound_of (E : EqSem T) (hLaw : Vff77e904.SC.EqSem.Sat E Es 𝓔 Ax b) {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → E.KeepsEff Es)
    (hDet : R false .det ∨ R b .det → E.DetSound Es)
    (hU : R false .fixUnif ∨ R b .fixUnif → E.Unif)
    (hUN : R false .fixUnifN ∨ R b .fixUnifN → E.UnifN) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Vff77e904.Ref.CEqJ.judg b j)) : j.Holds E :=
  Vff77e904.Ref.CDerOn.eq_sound_of hE hI hW1 hL hSg hG E hLaw hA1 hK hDet hU hUN h.toPrevious

/-- **(T2), without `eq-effect`**: an equation with the flag `b` that is derived without the rules
`eq-effect` holds of every `E` that satisfies the laws at `b`. -/
theorem CDerOn.eq_sound (E : EqSem T) (hLaw : Vff77e904.SC.EqSem.Sat E Es 𝓔 Ax b) {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    (hDet : R false .det ∨ R b .det → E.DetSound Es)
    (hU : R false .fixUnif ∨ R b .fixUnif → E.Unif)
    (hUN : R false .fixUnifN ∨ R b .fixUnifN → E.UnifN) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Vff77e904.Ref.CEqJ.judg b j)) : j.Holds E :=
  Vff77e904.Ref.CDerOn.eq_sound hE hI hW1 hL hSg hG E hLaw hA1 hR hR' hDet hU hUN h.toPrevious

variable {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- The two sides of an equation of regions derived without `eq-effect` are valid. -/
theorem CDerOn.eq_valid {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P :=
  Vff77e904.Ref.CDerOn.eq_valid hE hI hW1 hL hSg hG hA1 hR hR' h.toPrevious

/-- The two sides of an equation of label terms derived without `eq-effect` are valid. -/
theorem CDerOn.eq_valid_lab {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {t t' : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqLab b L t t' M)) : CValidLab L t M ∧ CValidLab L t' M :=
  Vff77e904.Ref.CDerOn.eq_valid_lab hE hI hW1 hL hSg hG hA1 hR hR' h.toPrevious

/-- The two sides of a derived equation of regions are valid, if there is an equality of thread
trees that satisfies the laws that are not laws of threads and keeps the predicates of effects. -/
theorem CEq.valid (E₀ : EqSem T) (hA1 : 𝓔.NoAcquire1) (hLaw : Vff77e904.SC.EqSem.Sat E₀ Es 𝓔 Ax false)
    (hK : E₀.KeepsEff Es) (hDet : E₀.DetSound Es) (hU : E₀.Unif) {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}
    (h : CEq Sg.lift 𝓔 Ax b (.reg L r r' P)) : CValidReg L r P ∧ CValidReg L r' P :=
  Vff77e904.Ref.CEq.valid hE hI hW1 hL hSg hG E₀ hA1 hLaw hK hDet hU (CEq.toPrevious h)

/-- The two sides of a derived equation of label terms are valid, under the same hypothesis. -/
theorem CEq.valid_lab (E₀ : EqSem T) (hA1 : 𝓔.NoAcquire1) (hLaw : Vff77e904.SC.EqSem.Sat E₀ Es 𝓔 Ax false)
    (hK : E₀.KeepsEff Es) (hDet : E₀.DetSound Es) (hU : E₀.Unif) {t t' : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k}
    (h : CEq Sg.lift 𝓔 Ax b (.lab L t t' M)) : CValidLab L t M ∧ CValidLab L t' M :=
  Vff77e904.Ref.CEq.valid_lab hE hI hW1 hL hSg hG E₀ hA1 hLaw hK hDet hU (CEq.toPrevious h)

end Ref

end SSA.V2cf150ea
