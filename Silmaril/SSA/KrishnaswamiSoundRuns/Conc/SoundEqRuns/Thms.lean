module

public import Silmaril.SSA.KrishnaswamiSoundRuns.Conc.SoundEqRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSoundRuns.Conc.SoundEqRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundEqRuns.lean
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

/-- Forget the equality witness, retaining validity of both endpoints. -/
theorem _root_.SSA.Designated.Ref.CJudg.SemRuns.validRuns
    {E : Bool → EqSemRuns T} {Es : EffSem I} {j : CJudg T 𝓔}
    (h : j.SemRuns E Es) : j.ValidRuns Es :=
  CJudg.SemRuns.proof_sr_validRuns h

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Project to run validity when the moded safety relation implies run safety. -/
theorem _root_.SSA.Designated.Ref.CJudg.SemInRuns.validRuns
    {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSemRuns T}
    {Es : EffSem I} {j : CJudg T 𝓔} (h : j.SemInRuns 𝒮 E Es) (hS : 𝒮.ToRuns 𝓔) :
    j.ValidRuns Es :=
  CJudg.SemInRuns.proof_sr_validRuns h hS

/-- Project the safety component of typings in either mode. -/
theorem _root_.SSA.Designated.Ref.CJudg.SemInRuns.tySafe
    {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSemRuns T}
    {Es : EffSem I} {j : CJudg T 𝓔} (h : j.SemInRuns 𝒮 E Es) : Lockset.Ref.CJudg.TySafeIn 𝒮 j :=
  CJudg.SemInRuns.proof_sr_tySafe h

/-- SC safety on runs recovers the unparameterized judgment semantics. -/
theorem _root_.SSA.Designated.Ref.CJudg.semInRuns_scRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {E : Bool → EqSemRuns T} {Es : EffSem I}
    {j : CJudg T 𝓔} : j.SemInRuns (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) E Es ↔ j.SemRuns E Es :=
  CJudg.proof_sr_semInRuns_scRuns hE hI hW1 hL hSg

/-- Interpret every enabled rule with moded safety, parametric effects and equality on runs. -/
theorem CDerOn.soundInRuns (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T) {Es : EffSem I}
    {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : ∀ b, R b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, R b .roInv → ∀ μ, (𝒮.rel μ).RoInvAt Es μ)
    (h𝒮 : 𝒮.ToRuns 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemInRuns 𝒮 E Es :=
  CDerOn.proof_sr_soundInRuns 𝒮 E hE hI hW1 hL hSg hG hLaw hK hDet hU hUN hRo h𝒮 h

/-- SC instance of the induction. Read-only invariance is supplied in both modes. -/
theorem CDerOn.soundOnRuns (E : Bool → EqSemRuns T) {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : ∀ b, R b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemRuns E Es :=
  CDerOn.proof_sr_soundOnRuns E hE hI hW1 hL hSg hG hLaw hK hDet hU hUN h

/-- Without inner effect replacement, validity needs no equality model. -/
theorem CDerOn.validOnRuns {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.ValidRuns Es :=
  CDerOn.proof_sr_validOnRuns hE hI hW1 hL hSg hG hR hR' h

end Ref

end SSA.RunOrder

namespace SSA.Designated.Ref.CJudg.SemRuns
end SSA.Designated.Ref.CJudg.SemRuns

namespace SSA.Ref.CJudg.SemRuns
export _root_.SSA.Designated.Ref.CJudg.SemRuns (validRuns)
end SSA.Ref.CJudg.SemRuns

namespace SSA.Designated.Ref.CJudg.SemInRuns
end SSA.Designated.Ref.CJudg.SemInRuns

namespace SSA.Ref.CJudg.SemInRuns
export _root_.SSA.Designated.Ref.CJudg.SemInRuns (validRuns tySafe)
end SSA.Ref.CJudg.SemInRuns

namespace SSA.Ref.CJudg
export _root_.SSA.Designated.Ref.CJudg (semInRuns_scRuns)
end SSA.Ref.CJudg

namespace SSA.Ref.CDerOn
export _root_.SSA.RunOrder.Ref.CDerOn (soundInRuns soundOnRuns validOnRuns)
end SSA.Ref.CDerOn
