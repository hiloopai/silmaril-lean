module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SafetySound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPartialRo.Conc.Sound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Sound.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V60339516

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

open _root_.SSA.Vff77e904.Ref hiding CDerOn CDer CStep CEq

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.soundIn_seg (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSem T) {Es : EffSem I}
    {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSem.Sat (E b) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, R b .roInv → ∀ μ, (𝒮.rel μ).RoInvAt Es μ)
    (hSC : R false .eqEffectReg ∨ R false .eqEffectLab → Vff77e904.Ref.Safety.Moded.ToSC 𝒮 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemInSeg 𝒮 E Es :=
  CDerOn.proof_soundIn_seg 𝒮 E hE hI hW1 hL hSg hG hA1 hLaw hK hDet hU hUN hRo hSC h

theorem CDerOn.sound_seg (E : Bool → EqSem T) {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSem.Sat (E b) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemSeg E Es :=
  CDerOn.proof_sound_seg E hE hI hW1 hL hSg hG hA1 hLaw hK hDet hU hUN h

section Corollaries

variable {Es : EffSem I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)

include hE hI hW1 hL hSg hG

/-- **(T1), without `eq-effect`**: a judgement derivable without the rules `eq-effect` is valid,
with
no hypothesis on equality.  A typing is safe in its mode and has the predicates of its effect.
The two sides of an equation are valid. -/
theorem CDerOn.valid_seg {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.ValidSeg Es :=
  CDerOn.proof_valid_seg hE hI hW1 hL hSg hG hA1 hR hR' h

theorem CDerOn.valid_of_seg (E₀ : EqSem T) {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R false .law → Vff77e904.SC.EqSem.Sat E₀ Es 𝓔 Ax false)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → E₀.KeepsEff Es)
    (hDet : R false .det → E₀.DetSound Es) (hU : R false .fixUnif → E₀.Unif)
    (hUN : R false .fixUnifN → E₀.UnifN) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) : j.ValidSeg Es :=
  CDerOn.proof_valid_of_seg hE hI hW1 hL hSg hG E₀ hA1 hLaw hK hDet hU hUN h

/-- **(T1), (T2)**, for all the rules: a derivable judgement has its meaning, if each `E b`
satisfies
the laws at `b` and has what `det` and `fix-unif` ask, and `E false` keeps the predicates of
effects. -/
theorem CDer.sound_seg (E : Bool → EqSem T) (hA1 : 𝓔.NoAcquire1)
    (hLaw : ∀ b, Vff77e904.SC.EqSem.Sat (E b) Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) (hDet : ∀ b, (E b).DetSound Es) (hU : ∀ b, (E b).Unif)
    {j : CJudg T 𝓔} (h : CDer Sg.lift 𝓔 Ax j) : j.SemSeg E Es :=
  CDer.proof_sound_seg hE hI hW1 hL hSg hG E hA1 hLaw hK hDet hU h

/-- A derivable judgement has its meaning, for an equality `E₀` that satisfies the laws that are not
laws of threads, keeps the predicates of effects and has what `det` and `fix-unif` ask, and "both
sides are safe" at the flag `true`. -/
theorem CDer.sound_inner_seg (E₀ : EqSem T) (hA1 : 𝓔.NoAcquire1)
    (hLaw : Vff77e904.SC.EqSem.Sat E₀ Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound Es) (hU : E₀.Unif) {j : CJudg T 𝓔} (h : CDer Sg.lift 𝓔 Ax j) :
    j.SemSeg (E₀.pick (EqSem.ofSafe T hE hW1)) Es :=
  CDer.proof_sound_inner_seg hE hI hW1 hL hSg hG E₀ hA1 hLaw hK hDet hU h

/-- **(T1), with `eq-effect`**: a derivable judgement is valid, if there is an equality of thread
trees that satisfies the laws that are not laws of threads, keeps the predicates of effects and
has what `det` and `fix-unif` ask. -/
theorem CDer.valid_seg (E₀ : EqSem T) (hA1 : 𝓔.NoAcquire1) (hLaw : Vff77e904.SC.EqSem.Sat E₀ Es 𝓔 Ax false)
    (hK : E₀.KeepsEff Es) (hDet : E₀.DetSound Es) (hU : E₀.Unif) {j : CJudg T 𝓔}
    (h : CDer Sg.lift 𝓔 Ax j) : j.ValidSeg Es :=
  (CDer.sound_inner_seg hE hI hW1 hL hSg hG E₀ hA1 hLaw hK hDet hU h).valid

end Corollaries

end Ref

end SSA.V60339516
