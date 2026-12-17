module

public import Silmaril.SSA.KrishnaswamiRAErasedRuns.RA.SafetyRunsErase.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyInst.Part1.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.DetConv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.RA.SafetyRunsErase

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyRunsErase.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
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

section

variable (R) {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

variable {𝓔 : CEffAlg T} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- **The safety clause of a judgement in the relation of RA on runs is its safety clause on runs
in SC.** -/
theorem raRunsSafety_safeIn_iff (j : CJudg T 𝓔) : j.SafeIn (V63e9a0d7.Ref.raRunsSafety R hSg) ↔ j.Safe :=
  proof_raRunsSafety_safeIn_iff R hSg j

/-- What is valid in the relation of RA on runs is valid on runs. -/
theorem raRunsSafety_toRuns : Safety.Moded.ToRuns (V63e9a0d7.Ref.raRunsSafety R hSg) 𝓔 :=
  proof_raRunsSafety_toRuns R hSg

/-- **The meaning of a judgement in the relation of RA on runs is its meaning on runs and on the
order in SC.** -/
theorem CJudg.semIn_raRuns {E : Bool → EqSemRuns T} {j : CJudg T 𝓔} :
    j.SemIn (V63e9a0d7.Ref.raRunsSafety R hSg) E ↔ j.Sem E :=
  CJudg.proof_semIn_raRuns R hSg

end

variable (R) {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.sound_ra (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot T) .tot)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemIn (V63e9a0d7.Ref.raRunsSafety R hSg) E :=
  CDerOn.proof_sound_ra R E hSg h𝓔 hnb hLaw hLe hDet hU hUN hRoT h

end Ref

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The one soundness on runs at the relation of RA on runs, at the standard model.** -/
theorem sound_ra_std_ofLaws {𝓔 : Ref.CEffAlg (Designated.SC.Std.thr 𝔸)} {Ax : CAx (Designated.SC.Std.thr 𝔸)}
    (E : Bool → EqSemRuns (Designated.SC.Std.thr 𝔸)) {Rl : Bool → CRuleD16 → Prop}
    (h𝓔 : 𝓔.ActValid)
    (hLaw : ∀ b, Rl b .law → SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (Designated.SC.Std.thr 𝔸)) .tot)
    {j : CJudg (Designated.SC.Std.thr 𝔸) 𝓔} (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl j) :
    j.SemIn (Ref.raRunsSafety (overT 𝔸) Designated.SC.Std.specs_valid) E :=
  Ref.CDerOn.sound_ra (overT 𝔸) E Designated.SC.Std.specs_valid h𝓔 Std.not_blocked hLaw hLe hDet
    hU hUN hRoT h

/-- **The same at the equality of pools on runs of the standard model, with the laws and the rule
`det` proved**: `SC.Std.CDerOn.sound_std`, read in the relation of RA on runs.  What is
left as a hypothesis, each asked only if the set of rules has the rule: `fix-unif` for every map,
`ro-inv` in the total mode. -/
theorem sound_ra_std {Rl : Bool → CRuleD16 → Prop}
    (hU : ∀ b, Rl b .fixUnif → (Designated.SC.Std.poolEqRuns 𝔸).Unif)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (Designated.SC.Std.thr 𝔸)) .tot)
    {j : CJudg (Designated.SC.Std.thr 𝔸) (SC.Std.eff 𝔸)}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift (SC.Std.eff 𝔸) (Designated.SC.Std.ax 𝔸) Rl j) :
    j.SemIn (Ref.raRunsSafety (overT 𝔸) Designated.SC.Std.specs_valid) fun _ => Designated.SC.Std.poolEqRuns 𝔸 :=
  (CJudg.semIn_raRuns (overT 𝔸) Designated.SC.Std.specs_valid).2
    (SC.Std.CDerOn.sound_std hU hRoT h)

end RAV

end SSA.Vff77e904
