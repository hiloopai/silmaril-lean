module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffInst.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EffStd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffStd.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- The predicates of effects of a model hold of its generators. -/
theorem _root_.SSA.Designated.SC.EffGens.std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) {Sg : Specs I.toInterpretation}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (𝓔 : CEffAlg T) (h𝓔 : 𝓔.ActValid) : EffGens (EffSem.std hE hI hW1 hL) Sg 𝓔 :=
  _root_.SSA.Designated.SC.EffGens.proof_std hE hI hW1 hL hSg 𝓔 h𝓔

/-- **(T1), with the predicates of effects of the model, without `eq-effect`.**  A judgement
derivable without the rules `eq-effect` is safe, and it has the effect clause read by `Ψ_ro`,
`Ψ_det` and `Ψ_nb` of the machine of threads. -/
theorem CDerOn.valid_std {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : j.Valid (EffSem.std hE hI hW1 hL) :=
  CDerOn.valid hE hI hW1 hL hSg (EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔) hR hR' h

/-- **(T1), with the predicates of effects of the model.**  A derivable judgement is safe, and it
has the effect clause read by `Ψ_ro`, `Ψ_det` and `Ψ_nb` of the machine of threads, if there is an
equality of thread trees that satisfies the laws that are not laws of threads, keeps these
predicates, and has what the rules `det` and `fix-unif` ask. -/
theorem CDer.valid_std {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    (E₀ : EqSem T)
    (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif) {j : CJudg T 𝓔}
    (h : CDer Sg 𝓔 Ax j) : j.Valid (EffSem.std hE hI hW1 hL) :=
  CDer.valid hE hI hW1 hL hSg (EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔) E₀ hLaw hK hDet hU h

end Ref

end SSA.Designated
