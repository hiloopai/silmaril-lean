module

public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.SoundOrder.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqTEqPoolR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSoundOrderEq.Conc.SoundOrderEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundOrderEq.lean
   Revision 3e0e589565ee1810ba65365ae8e9dcc325f5510f.
   See docs/ssa/ssa-v2/krishnaswami-sound-order-eq.md. -/

/-! The inner pool equality supplies both comparisons for effect transfer. -/

public section

namespace SSA.RunOrder.Ref

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}

variable {R : Bool → CRuleD16 → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hDS : DetSeq T) (hDF : DetLoop T) (hRo : ∀ b, ¬ R b .roInv)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hL hSg h𝓔 hnb hDS hDF hRo hAx

/-- Both modes permit equation-to-effect rules. The axiom premise asks for typed equality
only when both endpoints have valid region triples. -/
theorem CDerOn.effR_eq {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    Lockset.Ref.CJudg.TySafeIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) j ∧ CJudg.EffR j :=
  CDerOn.proof_effR_eq hE hI hW1 hL hSg h𝓔 hnb hDS hDF hRo hAx h

theorem CDerOn.reg_effR_eq {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) : CEffRegR L r P (𝓔.fx ε) :=
  (CDerOn.effR_eq hE hI hW1 hL hSg h𝓔 hnb hDS hDF hRo hAx h).2

theorem CDerOn.lab_effR_eq {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.lab μ L t M)) : CEffLabR L t M :=
  (CDerOn.effR_eq hE hI hW1 hL hSg h𝓔 hnb hDS hDF hRo hAx h).2

end SSA.RunOrder.Ref

namespace SSA.Ref.CDerOn
export _root_.SSA.RunOrder.Ref.CDerOn (effR_eq reg_effR_eq lab_effR_eq)
end SSA.Ref.CDerOn
