module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffStd.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Sound.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EffStd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffStd.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- The predicates of effects of a model hold of its generators. -/
theorem EffGens9BA.std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) {Sg : SpecsD16 I} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (𝓔 : CEffAlg9BA T) : EffGens9BA (EffSemD16.std hE hI hW1 hL) Sg 𝓔 :=
  EffGens9BA.proof_std hE hI hW1 hL hSg 𝓔

/-- **(T1), with the predicates of effects of the model, without `eq-effect`.**  A judgement
derivable without the rules `eq-effect` is safe, and it has the effect clause read by `Ψ_ro`,
`Ψ_det` and `Ψ_nb` of the machine of threads. -/
theorem CDerOn9BA.valid_std {Sg : SpecsD16 I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {j : CJudg9BA T 𝓔}
    (h : CDerOn9BA Sg 𝓔 Ax R j) : j.Valid (EffSemD16.std hE hI hW1 hL) :=
  CDerOn9BA.valid hE hI hW1 hL hSg (EffGens9BA.std hE hI hW1 hL hSg 𝓔) hR hR' h

/-- **(T1), with the predicates of effects of the model.**  A derivable judgement is safe, and it
has the effect clause read by `Ψ_ro`, `Ψ_det` and `Ψ_nb` of the machine of threads, if there is an
equality of thread trees that satisfies the laws that are not laws of threads, keeps these
predicates, and has what the rules `det` and `fix-unif` ask. -/
theorem CDer9BA.valid_std {Sg : SpecsD16 I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T} (E₀ : EqSemD16 T)
    (hLaw : E₀.Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    (hDet : E₀.DetSound9BA (EffSemD16.std hE hI hW1 hL)) (hU : E₀.Unif) {j : CJudg9BA T 𝓔}
    (h : CDer9BA Sg 𝓔 Ax j) : j.Valid (EffSemD16.std hE hI hW1 hL) :=
  CDer9BA.valid hE hI hW1 hL hSg (EffGens9BA.std hE hI hW1 hL hSg 𝓔) E₀ hLaw hK hDet hU h

end Ref

end SSA
