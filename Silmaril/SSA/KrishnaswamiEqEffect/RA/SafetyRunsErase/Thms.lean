module

public import Silmaril.SSA.KrishnaswamiEqEffect.RA.SafetyInstOrder.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.DetConv.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.SafetyRunsErase.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.RA.SafetyRunsErase

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/RA/SafetyRunsErase.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

variable {R} {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
  {A : Set (LPart 𝔸 W T.Fml)}

variable (R) {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.sound_ra (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemIn (V63e9a0d7.Ref.raRunsSafety R hSg) E :=
  CDerOn.proof_sound_ra R E hSg h𝓔 hnb hLaw hLe hDet hU hUN h

end Ref

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem sound_ra_std_ofLaws {𝓔 : Ref.CEffAlg (Designated.SC.Std.thr 𝔸)} {Ax : CAx (Designated.SC.Std.thr 𝔸)}
    (E : Bool → EqSemRuns (Designated.SC.Std.thr 𝔸)) {Rl : Bool → CRuleD16 → Prop}
    (h𝓔 : 𝓔.ActValid)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg (Designated.SC.Std.thr 𝔸) 𝓔} (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl j) :
    j.SemIn (Ref.raRunsSafety (overT 𝔸) Designated.SC.Std.specs_valid) E :=
  Ref.CDerOn.sound_ra (overT 𝔸) E Designated.SC.Std.specs_valid h𝓔 Std.not_blocked hLaw hLe hDet
    hU hUN h

/-- Interpret a standard derivation on runs with RA safety and SC pool equations. -/
theorem sound_ra_std {Rl : Bool → CRuleD16 → Prop}
    (hU : ∀ b, Rl b .fixUnif → (Designated.SC.Std.poolEqRuns 𝔸).Unif)
    {j : CJudg (Designated.SC.Std.thr 𝔸) (Vff77e904.SC.Std.eff 𝔸)}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (Designated.SC.Std.ax 𝔸) Rl j) :
    j.SemIn (Ref.raRunsSafety (overT 𝔸) Designated.SC.Std.specs_valid) fun _ => Designated.SC.Std.poolEqRuns 𝔸 :=
  (Vff77e904.Ref.CJudg.semIn_raRuns (overT 𝔸) Designated.SC.Std.specs_valid).2
    (SC.Std.CDerOn.sound_std hU h)

end RAV

end SSA.Va743ddf4
