module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffInst.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffGen.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Sound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.EffStd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffStd.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- The predicates of effects of a model hold of its generators. -/
theorem _root_.SSA.Vff77e904.SC.EffGens.std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) {Sg : Specs I.toInterpretation}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (𝓔 : CEffAlg T) (h𝓔 : 𝓔.ActValid) : SC.EffGens (EffSem.std hE hI hW1 hL) Sg 𝓔 :=
  _root_.SSA.Vff77e904.SC.EffGens.proof_std hE hI hW1 hL hSg 𝓔 h𝓔

/-- **(T1), with the predicates of effects of the model, without `eq-effect`.**  A judgement
derivable without the rules `eq-effect` is safe, and it has the effect clause read by `Ψ_ro`,
`Ψ_det` and `Ψ_nb` of the machine of threads. -/
theorem CDerOn.valid_std {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) : j.ValidSeg (EffSem.std hE hI hW1 hL) :=
  CDerOn.valid_seg hE hI hW1 hL hSg (SC.EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔) hA1 hR hR' h

theorem CDer.valid_std {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    (E₀ : EqSem T) (hA1 : 𝓔.NoAcquire1)
    (hLaw : SC.EqSem.Sat E₀ (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif) {j : CJudg T 𝓔}
    (h : CDer Sg.lift 𝓔 Ax j) : j.ValidSeg (EffSem.std hE hI hW1 hL) :=
  CDer.valid_seg hE hI hW1 hL hSg (SC.EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔) E₀ hA1 hLaw hK hDet hU h

end Ref

end SSA.Vff77e904
