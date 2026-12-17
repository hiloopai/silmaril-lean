module

public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.SoundPoolRuns.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.SoundEqRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Conc.SoundPoolRuns

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/SoundPoolRuns.lean` at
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}
  {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.sem_pool_runsSeg {Es : EffSem I} {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.Sat (SSA.SC.EqSemRuns.pool T hE hI hW1 hL) Es 𝓔 Ax b)
    (hDet : ∀ b, R b .det → (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).Unif)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemRunsSeg (fun _ => SSA.SC.EqSemRuns.pool T hE hI hW1 hL) Es :=
  CDerOn.sound_runsSeg (fun _ => SSA.SC.EqSemRuns.pool T hE hI hW1 hL) hE hI hW1 hL hSg hG hA1 hLaw
    (fun h => (h.elim (hR _) (hR' _)).elim) ⟨hR _, hR' _⟩ hDet hU
    (fun _ _ => SSA.SC.EqSemRuns.pool_unifN T hE hI hW1 hL) h

theorem CDerOn.eqReg_pool_runsSeg {Es : EffSem I} {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.Sat (SSA.SC.EqSemRuns.pool T hE hI hW1 hL) Es 𝓔 Ax b)
    (hDet : ∀ b, R b .det → (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧
      SSA.SC.CEqRegRuns (SSA.SC.EqSemRuns.pool T hE hI hW1 hL) L r r' P :=
  have he : SSA.SC.CEqRegRuns (SSA.SC.EqSemRuns.pool T hE hI hW1 hL) L r r' P :=
    CDerOn.sem_pool_runsSeg hE hI hW1 hL hSg hG hA1 hR hR' hLaw hDet hU h
  ⟨he.left, he.right, he⟩

theorem CDerOn.leRet_eqReg_runsSeg {Es : EffSem I} {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.Sat (SSA.SC.EqSemRuns.pool T hE hI hW1 hL) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab →
      (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).KeepsEff Es)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : ∀ b, R b .det → (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  CDerOn.proof_leRet_eqReg_runsSeg hE hI hW1 hL hSg hG hA1 hLaw hK hEE hDet hU h

theorem CDerOn.leRet_eqLab_runsSeg {Es : EffSem I} {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.Sat (SSA.SC.EqSemRuns.pool T hE hI hW1 hL) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab →
      (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).KeepsEff Es)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : ∀ b, R b .det → (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {b : Bool} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqLab b L t t' M)) :
    ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
      supp q.1 ⊆ D → Pool.LeRet I.Mt T.sem D (t.den γ e) (t'.den γ e) q.1 :=
  CDerOn.proof_leRet_eqLab_runsSeg hE hI hW1 hL hSg hG hA1 hLaw hK hEE hDet hU h

end SSA.V029ee33c.Ref
