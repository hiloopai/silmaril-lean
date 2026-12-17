module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.SoundEqRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundPoolRuns.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Conc/SoundPoolRuns.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}
  {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.proof_sem_pool_runsSeg {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.Sat (EqSemRuns.pool T hE hI hW1 hL) Es 𝓔 Ax b)
    (hDet : ∀ b, R b .det → (EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemRunsSeg (fun _ => EqSemRuns.pool T hE hI hW1 hL) Es :=
  CDerOn.sound_runsSeg (fun _ => EqSemRuns.pool T hE hI hW1 hL) hE hI hW1 hL hSg hG hA1 hLaw
    (fun h => (h.elim (hR _) (hR' _)).elim) ⟨hR _, hR' _⟩ hDet hU
    (fun _ _ => EqSemRuns.pool_unifN T hE hI hW1 hL) h

theorem CDerOn.proof_eqReg_pool_runsSeg {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.Sat (EqSemRuns.pool T hE hI hW1 hL) Es 𝓔 Ax b)
    (hDet : ∀ b, R b .det → (EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧
      CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P :=
  have he : CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P :=
    CDerOn.proof_sem_pool_runsSeg hE hI hW1 hL hSg hG hA1 hR hR' hLaw hDet hU h
  ⟨he.left, he.right, he⟩

theorem CDerOn.proof_leRet_eqReg_runsSeg {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.Sat (EqSemRuns.pool T hE hI hW1 hL) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab →
      (EqSemRuns.pool T hE hI hW1 hL).KeepsEff Es)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : ∀ b, R b .det → (EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      SSA.Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 := by
  have he : CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P :=
    CDerOn.sound_runsSeg (fun _ => EqSemRuns.pool T hE hI hW1 hL) hE hI hW1 hL hSg hG hA1 hLaw hK hEE
      hDet hU (fun _ _ => EqSemRuns.pool_unifN T hE hI hW1 hL) h
  exact fun γ q hq D hD hqD => (he γ q hq D hD hqD).2.2.1

theorem CDerOn.proof_leRet_eqLab_runsSeg {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.Sat (EqSemRuns.pool T hE hI hW1 hL) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab →
      (EqSemRuns.pool T hE hI hW1 hL).KeepsEff Es)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : ∀ b, R b .det → (EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {b : Bool} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqLab b L t t' M)) :
    ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
      supp q.1 ⊆ D → SSA.Pool.LeRet I.Mt T.sem D (t.den γ e) (t'.den γ e) q.1 := by
  have he : CEqLabRuns (EqSemRuns.pool T hE hI hW1 hL) L t t' M :=
    CDerOn.sound_runsSeg (fun _ => EqSemRuns.pool T hE hI hW1 hL) hE hI hW1 hL hSg hG hA1 hLaw hK hEE
      hDet hU (fun _ _ => EqSemRuns.pool_unifN T hE hI hW1 hL) h
  exact fun γ e q hq D hD hqD => (he γ e q hq D hD hqD).2.2.1

end Ref

end SSA.Va743ddf4
