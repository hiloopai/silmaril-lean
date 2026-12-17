module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqFalseOrder.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.SC.Conc.EqFalseOrder

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Conc/EqFalseOrder.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hnb hL hSg h𝓔 hAx

theorem CDerOn.leRet_eqReg_false {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      SSA.Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  CDerOn.proof_leRet_eqReg_false hE hI hW1 hnb hL hSg h𝓔 hAx hA1 hEE hLaw hDet hU h

theorem CDerOn.leRet_eqLab_false {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : CDerOn Sg.lift 𝓔 Ax R (.eqLab false L t t' M)) :
    ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
      supp q.1 ⊆ D → SSA.Pool.LeRet I.Mt T.sem D (t.den γ e) (t'.den γ e) q.1 :=
  CDerOn.proof_leRet_eqLab_false hE hI hW1 hnb hL hSg h𝓔 hAx hA1 hEE hLaw hDet hU h

end Ref

end SSA.Va743ddf4
