module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.Rules.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/EffStd.lean`
at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. See `NOTICES/KrishnaswamiSSA`.

His statements use the partial read-only rule. Silmaril obtains them
from his preceding results by inclusion of the revised derivations.
-/

public section

namespace SSA.V2cf150ea

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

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
  Vff77e904.Ref.CDerOn.valid_std hE hI hW1 hL hSg h𝓔 hA1 hR hR' h.toPrevious

/-- With all rules enabled, recover safety and the standard effect predicates from an
inner equality that satisfies the laws, preserves effects and supports determinacy and uniformity. -/
theorem CDer.valid_std {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    (E₀ : EqSem T) (hA1 : 𝓔.NoAcquire1)
    (hLaw : Vff77e904.SC.EqSem.Sat E₀ (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif) {j : CJudg T 𝓔}
    (h : CDer Sg.lift 𝓔 Ax j) : j.ValidSeg (EffSem.std hE hI hW1 hL) :=
  Vff77e904.Ref.CDer.valid_std hE hI hW1 hL hSg h𝓔 E₀ hA1 hLaw hK hDet hU (CDer.toPrevious h)

end Ref

end SSA.V2cf150ea
