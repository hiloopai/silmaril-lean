module

public import Silmaril.SSA.Krishnaswami.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EffStd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffStd.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- The predicates of effects of a model hold of its generators. -/
theorem EffGensRev.std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) {Sg : Specs I} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (𝓔 : CEffAlgRev T) : EffGensRev (EffSem.std hE hI hW1 hL) Sg 𝓔 :=
  EffGensRev.proof_std hE hI hW1 hL hSg 𝓔

/-- **(T1), with the predicates of effects of the model, without `eq-effect`.**  A judgement
derivable without the rules `eq-effect` is safe, and it has the effect clause read by `Ψ_ro`, `Ψ_det`
and `Ψ_nb` of the machine of threads. -/
theorem CDerOnRev.valid_std {Sg : Specs I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgRev T} {Ax : CAx T} {R : CRuleRev → Prop}
    (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab) {j : CJudgRev T 𝓔}
    (h : CDerOnRev Sg 𝓔 Ax R j) : j.Valid (EffSem.std hE hI hW1 hL) :=
  CDerOnRev.valid hE hI hW1 hW2 hL hSg (EffGensRev.std hE hI hW1 hL hSg 𝓔) hR hR' h

/-- **(T1), with the predicates of effects of the model.**  A derivable judgement is safe, and it
has the effect clause read by `Ψ_ro`, `Ψ_det` and `Ψ_nb` of the machine of threads, if there is an
equality of thread trees that satisfies the laws that are not laws of threads, keeps these
predicates, and has what the rules `det` and `fix-unif` ask. -/
theorem CDerRev.valid_std {Sg : Specs I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgRev T} {Ax : CAx T} (E₀ : EqSemRev T)
    (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif) {j : CJudgRev T 𝓔}
    (h : CDerRev Sg 𝓔 Ax j) : j.Valid (EffSem.std hE hI hW1 hL) :=
  CDerRev.valid hE hI hW1 hW2 hL hSg (EffGensRev.std hE hI hW1 hL hSg 𝓔) E₀ hLaw hK hDet hU h

end Ref

end SSA
