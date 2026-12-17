module

public import Silmaril.SSA.KrishnaswamiOpSpecs.RA.SafetyInst.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.Typed.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.RA.SafetyInst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInst.lean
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

variable {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

variable {R} {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
  {A : Set (LPart 𝔸 W T.Fml)}

section

variable (R) {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

variable {𝓔 : CEffAlg T} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- The safety clause of a judgement in the RA relation is its safety clause in SC. -/
theorem raSafety_safeIn_iff (j : CJudg T 𝓔) : j.SafeIn (Specified.Ref.raSafety R hSg) ↔ j.SafeByThread :=
  proof_raSafety_safeIn_iff R hSg j

/-- What is valid in the RA relation is valid in SC. -/
theorem raSafety_toSC : Safety.Moded.ToSC (Specified.Ref.raSafety R hSg) 𝓔 :=
  proof_raSafety_toSC R hSg

end

variable (R) {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.sound_ra_seg (E : Bool → EqSem T) {Es : EffSem I} {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, Rl b .law → SC.EqSem.Sat (E b) Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : CJudg.RSafe R j :=
  CDerOn.proof_sound_ra_seg R E hSg hG hA1 hLaw hK hDet hU hUN h

end Ref

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(RA-T1) at the standard model**: a judgement derivable from the specifications of the
standard actions is valid for `overT 𝔸`. -/
theorem sound_ra_std_seg {𝓔 : Ref.CEffAlg (Designated.SC.Std.thr 𝔸)} {Ax : CAx (Designated.SC.Std.thr 𝔸)}
    (E : Bool → EqSem (Designated.SC.Std.thr 𝔸)) {Es : EffSem (Designated.SC.Std.model 𝔸)} {Rl : Bool → CRuleD16 → Prop}
    (hG : SC.EffGens Es (Designated.SC.Std.specs 𝔸) 𝓔)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, Rl b .law → SC.EqSem.Sat (E b) Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg (Designated.SC.Std.thr 𝔸) 𝓔} (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl j) :
    CJudg.RSafe (overT 𝔸) j :=
  CDerOn.sound_ra_seg (overT 𝔸) E Designated.SC.Std.specs_valid
    hG hA1 hLaw hK hDet hU hUN h

end RAV

end SSA.Vff77e904
