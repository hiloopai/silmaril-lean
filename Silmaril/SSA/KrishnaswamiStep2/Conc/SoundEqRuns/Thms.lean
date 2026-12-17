module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundEqRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.SoundEqRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundEqRuns.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- A judgement that has its meaning on runs is valid on runs: the two sides of an equation are
valid on runs. -/
theorem CJudg.SemRunsSeg.validRunsSeg {E : Bool → EqSemRuns T} {Es : EffSem I} {j : CJudg T 𝓔}
    (h : j.SemRunsSeg E Es) : j.ValidRunsSeg Es :=
  CJudg.SemRunsSeg.proof_validRunsSeg h

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- The relation with validity on runs at the partial mode: what is valid in it is valid on runs,
by definition. -/
theorem scRunsSafety_toRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) : Safety.Moded.ToRuns (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) 𝓔 :=
  proof_scRunsSafety_toRuns hE hI hW1 hL hSg

/-- A relation whose judgements are valid in SC, (S), has them valid on runs. -/
theorem Safety.Moded.ToSC.toRuns {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} (h : Safety.Moded.ToSC 𝒮 𝓔) : Safety.Moded.ToRuns 𝒮 𝓔 :=
  fun j hj => (h j hj).safe

/-- The relation of SC: what is valid in it is valid on runs. -/
theorem scSafety_toRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) : Safety.Moded.ToRuns (Specified.Ref.scSafety hE hI hW1 hL hSg) 𝓔 :=
  (scSafety_toSC hE hI hW1 hL hSg).toRuns

/-- A judgement that has its meaning in a relation whose judgements are valid on runs is valid on
runs. -/
theorem CJudg.SemInRunsSeg.validRunsSeg {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSemRuns T}
    {Es : EffSem I} {j : CJudg T 𝓔} (h : j.SemInRunsSeg 𝒮 E Es) (hS : Safety.Moded.ToRuns 𝒮 𝓔) :
    j.ValidRunsSeg Es :=
  CJudg.SemInRunsSeg.proof_validRunsSeg h hS

/-- A judgement that has its meaning in a relation has its safety clause: a typing is valid in the
relation of its mode. -/
theorem CJudg.SemInRunsSeg.tySafe {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSemRuns T}
    {Es : EffSem I} {j : CJudg T 𝓔} (h : j.SemInRunsSeg 𝒮 E Es) : j.TySafeIn 𝒮 :=
  CJudg.SemInRunsSeg.proof_tySafe h

/-- In the relation with validity on runs at the partial mode the meaning of a judgement is
`CJudg.SemRunsSeg`. -/
theorem CJudg.semInRunsSeg_scRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {E : Bool → EqSemRuns T} {Es : EffSem I}
    {j : CJudg T 𝓔} : j.SemInRunsSeg (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) E Es ↔ j.SemRunsSeg E Es :=
  CJudg.proof_semInRunsSeg_scRuns hE hI hW1 hL hSg

theorem CDerOn.soundIn_runsSeg (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T) {Es : EffSem I}
    {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → SC.EqSemRuns.Sat (E b) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, R b .roInv → ∀ μ, (𝒮.rel μ).RoInvAt Es μ)
    (h𝒮 : Safety.Moded.ToRuns 𝒮 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemInRunsSeg 𝒮 E Es :=
  CDerOn.proof_soundIn_runsSeg 𝒮 E hE hI hW1 hL hSg hG hA1 hLaw hK hDet hU hUN hRo h𝒮 h

theorem CDerOn.sound_runsSeg (E : Bool → EqSemRuns T) {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → SC.EqSemRuns.Sat (E b) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemRunsSeg E Es :=
  CDerOn.proof_sound_runsSeg E hE hI hW1 hL hSg hG hA1 hLaw hK hDet hU hUN h

theorem CDerOn.valid_runsSeg {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.ValidRunsSeg Es :=
  CDerOn.proof_valid_runsSeg hE hI hW1 hL hSg hG hA1 hR hR' h

end Ref

end SSA.Vff77e904
