module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffInst.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EffStd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffStd.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- The predicates of effects of a model hold of its generators. -/
theorem EffGensD16.std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) {Sg : SpecsD16 I} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (𝓔 : CEffAlgD16 T) : EffGensD16 (EffSemD16.std hE hI hW1 hL) Sg 𝓔 :=
  EffGensD16.proof_std hE hI hW1 hL hSg 𝓔

/-- **(T1), with the predicates of effects of the model, without `eq-effect`.**  A judgement
derivable without the rules `eq-effect` is safe, and it has the effect clause read by `Ψ_ro`, `Ψ_det`
and `Ψ_nb` of the machine of threads. -/
theorem CDerOnD16.valid_std {Sg : SpecsD16 I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) : j.Valid (EffSemD16.std hE hI hW1 hL) :=
  CDerOnD16.valid hE hI hW1 hL hSg (EffGensD16.std hE hI hW1 hL hSg 𝓔) hR hR' h

/-- **(T1), with the predicates of effects of the model.**  A derivable judgement is safe, and it
has the effect clause read by `Ψ_ro`, `Ψ_det` and `Ψ_nb` of the machine of threads, if there is an
equality of thread trees that satisfies the laws that are not laws of threads, keeps these
predicates, and has what the rules `det` and `fix-unif` ask. -/
theorem CDerD16.valid_std {Sg : SpecsD16 I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T} (E₀ : EqSemD16 T)
    (hLaw : E₀.Sat (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSemD16.std hE hI hW1 hL)) (hU : E₀.Unif) {j : CJudgD16 T 𝓔}
    (h : CDerD16 Sg 𝓔 Ax j) : j.Valid (EffSemD16.std hE hI hW1 hL) :=
  CDerD16.valid hE hI hW1 hL hSg (EffGensD16.std hE hI hW1 hL hSg 𝓔) E₀ hLaw hK hDet hU h

end Ref

end SSA
