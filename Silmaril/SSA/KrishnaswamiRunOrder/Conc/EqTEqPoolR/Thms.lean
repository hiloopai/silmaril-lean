module

public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqTEqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqPoolR.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a)

variable (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hnb hL hSg h𝓔 hAx

/-- **(T2) for pools on runs, with no law of threads.**  An equation derived with no law of threads,
with any rules, `eq-effect`, `det` and `fix-unif` too, holds of the equality of pools on runs, where
no action of the model is blocked: it holds of equality at a type, and then (P7) on runs. -/
theorem CDerOn.eq_sound_poolR_inner {R : Bool → CRuleD16 → Prop} {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (j.judg false)) : j.Holds (EqSem.poolR T hE hI hW1 hL) :=
  CEqJ.holds_poolR_of_teq hE hI hW1 hnb hL (CDerOn.eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx h)

/-- An equation between regions derived with no law of threads, with any rules: both sides are
valid, and their pools are equal on runs at each part of the precondition. -/
theorem CDerOn.poolEqAtR_inner {R : Bool → CRuleD16 → Prop} {r r' : CTm T Γ ξ l .reg}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAtR r r' P :=
  (ceqReg_poolR_iff hE hI hW1 hL).1
    (CDerOn.eq_sound_poolR_inner hE hI hW1 hnb hL hSg h𝓔 hAx (j := .reg L r r' P) h)

end Ref

end SSA.RunOrder
