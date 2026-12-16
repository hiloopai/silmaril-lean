module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyInst.Part1.Thms
import Silmaril.Proofs.SSA.KrishnaswamiCAS.RA.SafetyInst.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInst.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

variable {R} {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
  {A : Set (LPart 𝔸 W T.Fml)}

section

variable (R) {Sg : SpecsD16 I} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

variable {𝓔 : CEffAlg9BA T} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- The safety clause of a judgement in the RA relation is its safety clause in SC. -/
theorem raSafety_safeIn_iff (j : CJudg9BA T 𝓔) : j.SafeIn (raSafety R hSg) ↔ j.Safe :=
  proof_raSafety_safeIn_iff R hSg j

/-- What is valid in the RA relation is valid in SC. -/
theorem raSafety_toSC : (raSafety R hSg).ToSC 𝓔 :=
  proof_raSafety_toSC R hSg

end

/-! ## (RA-T1) -/

variable (R) {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- **(RA-T1)**: a judgement derivable with the rules `Rl` is valid in the RA model.  It is the
generic soundness (`CDerOn.soundIn`) at the moded safety relation of RA.  The hypotheses are those
of `CDerOn.sound`, but for the four on the machine of the model, which the RA machine gives
(`RA/GhostBase.lean`, `Over.sc_w1`). -/
theorem CDerOn9BA.sound_ra_direct (E : Bool → EqSemD16 T) {Es : EffSemD16 I} {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens9BA Es Sg 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).Sat9BA Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound9BA Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg9BA T 𝓔} (h : CDerOn9BA Sg 𝓔 Ax Rl j) : CJudg9BA.RSafe R j :=
  CDerOn9BA.proof_sound_ra_direct R E hSg hG hLaw hK hDet hU hUN h

end Ref

/-! ## The standard model -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Ref

/-- **(RA-T1) at the standard model**: a judgement derivable from the specifications of the
standard actions is valid for `overT 𝔸`. -/
theorem sound_ra_std_direct {𝓔 : CEffAlg9BA (Std.thrD16 𝔸)} {Ax : CAx9BA (Std.thrD16 𝔸)}
    (E : Bool → EqSemD16 (Std.thrD16 𝔸)) {Es : EffSemD16 (Std.modelD16 𝔸)} {Rl : Bool → CRuleD16 → Prop}
    (hG : EffGens9BA Es (Std.specsD16 𝔸) 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).Sat9BA Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound9BA Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg9BA (Std.thrD16 𝔸) 𝓔} (h : CDerOn9BA (Std.specsD16 𝔸) 𝓔 Ax Rl j) :
    CJudg9BA.RSafe (overT 𝔸) j :=
  CDerOn9BA.sound_ra_direct (overT 𝔸) E Std.specs_validD16
    hG hLaw hK hDet hU hUN h

end RAV

end SSA
