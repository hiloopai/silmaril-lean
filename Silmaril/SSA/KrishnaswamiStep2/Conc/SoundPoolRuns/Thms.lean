module

public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolUnifEqRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundEqRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.SoundPoolRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundPoolRuns.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}
  {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- **(T1), (T2) on runs, for the equality of pools, without `eq-effect`.**  A judgement derivable
with the rules `R`, a set without the rules `eq-effect`, has its meaning on runs with the equality
of pools on runs at both flags. -/
theorem CDerOn.sem_pool_runsSeg {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    (hLaw : ∀ b, R b .law → SC.EqSemRuns.Sat (EqSemRuns.pool T hE hI hW1 hL) Es 𝓔 Ax b)
    (hDet : ∀ b, R b .det → (EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemRunsSeg (fun _ => EqSemRuns.pool T hE hI hW1 hL) Es :=
  CDerOn.sound_runsSeg (fun _ => EqSemRuns.pool T hE hI hW1 hL) hE hI hW1 hL hSg hG hA1 hLaw
    (fun h => (h.elim hR hR').elim) hDet hU
    (fun _ _ => EqSemRuns.pool_unifN T hE hI hW1 hL) h

/-- An equation of regions derived without `eq-effect`: both sides are valid on runs, and the
equality of pools on runs holds of them. -/
theorem CDerOn.eqReg_pool_runsSeg {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    (hLaw : ∀ b, R b .law → SC.EqSemRuns.Sat (EqSemRuns.pool T hE hI hW1 hL) Es 𝓔 Ax b)
    (hDet : ∀ b, R b .det → (EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧
      CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P :=
  have he : CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P :=
    CDerOn.sem_pool_runsSeg hE hI hW1 hL hSg hG hA1 hR hR' hLaw hDet hU h
  ⟨he.left, he.right, he⟩

/-- An equation of regions derived with the rules `R` is the order on runs at each part of the
precondition, under the hypotheses of `CDerOn.sound_runsSeg` at the equality of pools on runs. -/
theorem CDerOn.leRet_eqReg_runsSeg {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → SC.EqSemRuns.Sat (EqSemRuns.pool T hE hI hW1 hL) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab →
      (EqSemRuns.pool T hE hI hW1 hL).KeepsEff Es)
    (hDet : ∀ b, R b .det → (EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      SSA.Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  CDerOn.proof_leRet_eqReg_runsSeg hE hI hW1 hL hSg hG hA1 hLaw hK hDet hU h

/-- An equation of label terms derived with the rules `R` is the order on runs at each part of
each exit, under the hypotheses of `CDerOn.sound_runsSeg` at the equality of pools on runs. -/
theorem CDerOn.leRet_eqLab_runsSeg {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → SC.EqSemRuns.Sat (EqSemRuns.pool T hE hI hW1 hL) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab →
      (EqSemRuns.pool T hE hI hW1 hL).KeepsEff Es)
    (hDet : ∀ b, R b .det → (EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {b : Bool} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqLab b L t t' M)) :
    ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
      supp q.1 ⊆ D → SSA.Pool.LeRet I.Mt T.sem D (t.den γ e) (t'.den γ e) q.1 :=
  CDerOn.proof_leRet_eqLab_runsSeg hE hI hW1 hL hSg hG hA1 hLaw hK hDet hU h

end Ref

end SSA.Vff77e904
