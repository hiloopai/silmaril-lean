module

public import Silmaril.SSA.KrishnaswamiSoundRuns.Conc.SoundEqRuns.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Conc.EqPoolRuns.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolUnifEqRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSoundRuns.Conc.SoundPoolRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundPoolRuns.lean
   Revision bef04c9a2dff898a97acce06c42bdf1cdf917c57.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-sound-runs.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}
  {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Instantiate run equality with the pool for both flags, excluding inner effect replacement. -/
theorem CDerOn.sem_pool_runs {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    (hLaw : ∀ b, R b .law → (EqSemRuns.pool T hE hI hW1 hL).Sat Es 𝓔 Ax b)
    (hDet : ∀ b, R b .det → (EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemRuns (fun _ => EqSemRuns.pool T hE hI hW1 hL) Es :=
  CDerOn.proof_sr_sem_pool_runs hE hI hW1 hL hSg hG hR hR' hLaw hDet hU h

/-- Extract validity of each region and their pool equation at the given post. -/
theorem CDerOn.eqReg_pool_runs {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    (hLaw : ∀ b, R b .law → (EqSemRuns.pool T hE hI hW1 hL).Sat Es 𝓔 Ax b)
    (hDet : ∀ b, R b .det → (EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧
      CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P :=
  CDerOn.proof_sr_eqReg_pool_runs hE hI hW1 hL hSg hG hR hR' hLaw hDet hU h

/-- Project a derived region equation to the run order at every supported input. -/
theorem CDerOn.leRet_eqReg_runs {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : ∀ b, R b .law → (EqSemRuns.pool T hE hI hW1 hL).Sat Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab →
      (EqSemRuns.pool T hE hI hW1 hL).KeepsEff Es)
    (hDet : ∀ b, R b .det → (EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      _root_.SSA.Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  CDerOn.proof_sr_leRet_eqReg_runs hE hI hW1 hL hSg hG hLaw hK hDet hU h

/-- Project a label equation at every entry and compatible reservation. -/
theorem CDerOn.leRet_eqLab_runs {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : ∀ b, R b .law → (EqSemRuns.pool T hE hI hW1 hL).Sat Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab →
      (EqSemRuns.pool T hE hI hW1 hL).KeepsEff Es)
    (hDet : ∀ b, R b .det → (EqSemRuns.pool T hE hI hW1 hL).DetSound Es)
    (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {b : Bool} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqLab b L t t' M)) :
    ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
      supp q.1 ⊆ D → _root_.SSA.Pool.LeRet I.Mt T.sem D (t.den γ e) (t'.den γ e) q.1 :=
  CDerOn.proof_sr_leRet_eqLab_runs hE hI hW1 hL hSg hG hLaw hK hDet hU h

end Ref

end SSA.RunOrder

namespace SSA.Ref.CDerOn
export _root_.SSA.RunOrder.Ref.CDerOn (sem_pool_runs eqReg_pool_runs leRet_eqReg_runs leRet_eqLab_runs)
end SSA.Ref.CDerOn
