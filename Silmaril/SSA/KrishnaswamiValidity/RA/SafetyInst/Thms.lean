module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyInst.Thms
public import Silmaril.SSA.KrishnaswamiValidity.RA.Typed.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.RA.SafetyInst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInst.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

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

variable {𝓔 : Graded.CEffAlg T} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- The safety clause of a judgement in the RA relation is its safety clause in SC. -/
theorem Graded.raSafety_safeIn_iff (j : Graded.CJudg T 𝓔) : j.SafeIn (raSafety R hSg) ↔ j.Safe :=
  Graded.proof_raSafety_safeIn_iff R hSg j

/-- What is valid in the RA relation is valid in SC. -/
theorem Graded.raSafety_toSC : (raSafety R hSg).ToSCGraded 𝓔 :=
  Graded.proof_raSafety_toSC R hSg

end

/-! ## (RA-T1) -/

variable (R) {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- **(RA-T1)**: a judgement derivable with the rules `Rl` is valid in the RA model.  It is the
generic soundness (`CDerOn.soundIn`) at the moded safety relation of RA.  The hypotheses are those
of `CDerOn.sound`, but for the four on the machine of the model, which the RA machine gives
(`RA/GhostBase.lean`, `Over.sc_w1`). -/
theorem Graded.CDerOn.sound_ra (E : Bool → EqSemD16 T) {Es : EffSemD16 I} {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Graded.EffGens Es Sg 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).SatGraded Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound9BA Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax Rl j) : Graded.CJudg.RSafe R j :=
  Graded.CDerOn.proof_sound_ra R E hSg hG hLaw hK hDet hU hUN h

end Ref

/-! ## The standard model -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Ref

/-- **(RA-T1) at the standard model**: a judgement derivable from the specifications of the
standard actions is valid for `overT 𝔸`. -/
theorem Graded.sound_ra_std {𝓔 : Graded.CEffAlg (Std.thrD16 𝔸)} {Ax : CAx9BA (Std.thrD16 𝔸)}
    (E : Bool → EqSemD16 (Std.thrD16 𝔸)) {Es : EffSemD16 (Std.modelD16 𝔸)} {Rl : Bool → CRuleD16 → Prop}
    (hG : Graded.EffGens Es (Std.specsD16 𝔸) 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).SatGraded Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound9BA Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : Graded.CJudg (Std.thrD16 𝔸) 𝓔} (h : Graded.CDerOn (Std.specsD16 𝔸) 𝓔 Ax Rl j) :
    Graded.CJudg.RSafe (overT 𝔸) j :=
  Graded.CDerOn.sound_ra (overT 𝔸) E Std.specs_validD16
    hG hLaw hK hDet hU hUN h

end RAV

end SSA
