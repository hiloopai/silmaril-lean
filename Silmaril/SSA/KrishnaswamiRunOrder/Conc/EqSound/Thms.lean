module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.Sound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.EqSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSound.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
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
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)

include hE hI hW1 hL hSg hG

/-- **(T2)**: a derived equation with the flag `b` holds of `E b`, if each `E b` satisfies the laws at
`b` and `E false` keeps the predicates of effects: both sides are valid, and at each part of the
precondition, for every environment, their denotations are related. -/
theorem CEq.sound (E : Bool → EqSem T) (hLaw : ∀ b, (E b).SatRun Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) (hDet : ∀ b, (E b).DetSound Es) (hU : ∀ b, (E b).Unif)
    {j : CEqJ T} (h : CEq Sg.lift 𝓔 Ax b j) : j.Holds (E b) := by
  cases j <;> exact CDer.sound hE hI hW1 hL hSg hG E hLaw hK hDet hU h

/-- An equation derived without a law of threads holds of every `E` that satisfies the laws
that are not laws of threads and keeps the predicates of effects: of the inner equality `≈` of
(D12). -/
theorem CEq.sound_inner (E : EqSem T) (hLaw : E.SatRun Es 𝓔 Ax false) (hK : E.KeepsEff Es)
    (hDet : E.DetSound Es) (hU : E.Unif) {j : CEqJ T} (h : CEq Sg.lift 𝓔 Ax false j) :
    j.Holds E := by
  cases j <;> exact CDer.sound_inner hE hI hW1 hL hSg hG E hLaw hK hDet hU h

/-- **(T2), for a set of rules**: an equation with the flag `b` that is derived with the rules of
`R` holds of every `E` that satisfies the laws at `b` and, if `R false` has a rule `eq-effect`,
keeps the predicates of effects; and has what `det`, `fix-unif` and `fix-unif` for names ask,
where `R` has them at the flag `false` or at `b`: `E` is the equality at both flags. -/
theorem CDerOn.eq_sound_of (E : EqSem T) (hLaw : E.SatRun Es 𝓔 Ax b) {R : Bool → CRuleD16 → Prop}
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → E.KeepsEff Es)
    (hDet : R false .det ∨ R b .det → E.DetSound Es)
    (hU : R false .fixUnif ∨ R b .fixUnif → E.Unif)
    (hUN : R false .fixUnifN ∨ R b .fixUnifN → E.UnifN) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (j.judg b)) : j.Holds E :=
  CDerOn.proof_eq_sound_of hE hI hW1 hL hSg hG E hLaw hK hDet hU hUN h

/-- **(T2), without `eq-effect`**: an equation with the flag `b` that is derived without the rules
`eq-effect` holds of every `E` that satisfies the laws at `b`. -/
theorem CDerOn.eq_sound (E : EqSem T) (hLaw : E.SatRun Es 𝓔 Ax b) {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    (hDet : R false .det ∨ R b .det → E.DetSound Es)
    (hU : R false .fixUnif ∨ R b .fixUnif → E.Unif)
    (hUN : R false .fixUnifN ∨ R b .fixUnifN → E.UnifN) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (j.judg b)) : j.Holds E :=
  CDerOn.eq_sound_of hE hI hW1 hL hSg hG E hLaw (fun h => (h.elim hR hR').elim) hDet hU hUN h

variable {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- The two sides of an equation of regions derived without `eq-effect` are valid. -/
theorem CDerOn.eq_valid {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab)
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P :=
  (CDerOn.valid hE hI hW1 hL hSg hG hR hR' h).1

/-- The two sides of an equation of label terms derived without `eq-effect` are valid. -/
theorem CDerOn.eq_valid_lab {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqLab b L t t' M)) : CValidLab L t M ∧ CValidLab L t' M :=
  (CDerOn.valid hE hI hW1 hL hSg hG hR hR' h).1

/-- The two sides of a derived equation of regions are valid, if there is an equality of thread
trees that satisfies the laws that are not laws of threads and keeps the predicates of effects. -/
theorem CEq.valid (E₀ : EqSem T) (hLaw : E₀.SatRun Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound Es) (hU : E₀.Unif) {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CEq Sg.lift 𝓔 Ax b (.reg L r r' P)) : CValidReg L r P ∧ CValidReg L r' P :=
  (CDer.valid hE hI hW1 hL hSg hG E₀ hLaw hK hDet hU h).1

/-- The two sides of a derived equation of label terms are valid, under the same hypothesis. -/
theorem CEq.valid_lab (E₀ : EqSem T) (hLaw : E₀.SatRun Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound Es) (hU : E₀.Unif) {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CEq Sg.lift 𝓔 Ax b (.lab L t t' M)) : CValidLab L t M ∧ CValidLab L t' M :=
  (CDer.valid hE hI hW1 hL hSg hG E₀ hLaw hK hDet hU h).1

end Ref

end SSA.RunOrder
