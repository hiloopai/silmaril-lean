module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqTEqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolAdequacyR.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifEqR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolHolesR.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
  {P : CAssn T Γ}

theorem _root_.SSA.Designated.SC.PoolEqAtR.proof_equivR (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolEqAtR r r' P) :
    Pool.Fill.EquivR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  fun _ γo D p _ hγ hp hm => by
    have hD := supp_env_subset hγ
    have s := safeD_univ (hv γo.1 (p, γo.2) hm D hD hp)
    have s' := safeD_univ (hv' γo.1 (p, γo.2) hm D hD hp)
    obtain ⟨h1, h2⟩ := h γo.1 (p, γo.2) hm D hD hp
    exact ⟨Pool.LeR.of_leS (fun _ _ _ => subset_rfl) ⟨s, s', h1.1⟩ h1.2,
      Pool.LeR.of_leS (fun _ _ _ => subset_rfl) ⟨s', s, h2.1⟩ h2.2⟩

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hL hSg h𝓔 hAx

theorem _root_.SSA.Lockset.Ref.CDerOn.proof_sem_poolR {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif) {j : CJudg T 𝓔}
    (h : _root_.SSA.Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R j) :
    j.Sem ((EqSem.ofTEq T hE hI hW1).pick (EqSem.poolR T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) :=
  _root_.SSA.Lockset.Ref.CDerOn.sound ((EqSem.ofTEq T hE hI hW1).pick (EqSem.poolR T hE hI hW1 hL)) hE hI hW1 hL hSg
    (EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔)
    (fun b hc => by
      cases b with
      | false => exact sat_ofTEq_inner hE hI hW1 hL hAx
      | true => exact hLaw hc)
    (fun _ => keepsEff_ofTEq hE hI hW1 hL)
    (fun b hc => by
      cases b with
      | false => exact EqSem.ofTEq_detSound hE hI hW1 hL
      | true => exact hDet hc)
    (fun b hc => by
      cases b with
      | false => exact EqSem.ofTEq_unif hE hI hW1
      | true => exact hU hc)
    (fun b _ => by
      cases b with
      | false => exact EqSem.Unif.unifN (EqSem.ofTEq_unif hE hI hW1)
      | true => exact EqSem.poolR_unifN T hE hI hW1 hL) h

end Ref

end SSA.Designated
