module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.SafetySound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLawsR.Conc.Sound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Sound.lean
   Revision 3548d4609196fb85f5663512b73679f7edd3fe5a. See docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md. -/

@[expose] public section

namespace SSA.Lockset

open _root_.SSA.Designated _root_.SSA.Designated.Ref

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- A judgement that has its meaning in a relation has its safety clause: a typing is valid in the
relation of its mode. -/
theorem CJudg.SemIn.tySafe {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSem T} {Es : EffSem I}
    {j : CJudg T 𝓔} (h : Specified.Ref.CJudg.SemIn 𝒮 E Es j) : CJudg.TySafeIn 𝒮 j :=
  CJudg.SemIn.proof_tySafe h

/-- **Soundness for a safety relation** (notes/concurrent/safety.md 3.2): a judgement derivable
with the rules `R` has its meaning in the moded safety relation `𝒮`.  A typing is valid in the
relation of its mode, and has the predicates of its effect.  An equation with the flag `b` holds
of `E b`, if what is valid in `𝒮` is valid in SC.  The hypotheses on the model and on the equality
are those of `CDerOn.sound`; and
- where `R b` has the rule `ro-inv`: the relation of each mode has its safety clause, as the rule
  of that mode asks it (`SafeRel.RoInvAt`: in the partial mode with the premise that `F'` is
  lockset-free);
- where `R false` has a rule `eq-effect`: what is valid in `𝒮` is valid in SC.
The safety clause of a typing uses the laws and the clauses of the relation and nothing else,
but for `ro-inv`: it is `CStep.safeIn`, for every rule but `ro-inv` and the two `eq-effect`. -/
theorem CDerOn.soundIn_step (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSem T) {Es : EffSem I}
    {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : ∀ b, R b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, R b .roInv → ∀ μ, (𝒮.rel μ).RoInvAt Es μ)
    (hSC : R false .eqEffectReg ∨ R false .eqEffectLab → 𝒮.ToSC 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : Specified.Ref.CJudg.SemIn 𝒮 E Es j :=
  CDerOn.proof_soundIn_step 𝒮 E hE hI hW1 hL hSg hG hLaw hK hDet hU hUN hRo hSC h

end Ref

end SSA.Lockset
