module

public import Silmaril.SSA.KrishnaswamiStartedRA.SafetyRunsTotCl.Defs
public import Silmaril.SSA.KrishnaswamiSoundIn.SC.Conc.SoundRunsOrder.Thms

/-!
# Guarded soundness on RA holdings

[**Neel Krishnaswami**](../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/RA/SafetyRunsTotCl.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
See the [guarded RA guide](../../../../docs/ssa/ssa-v2/krishnaswami-started-ra.md).
-/

public section

namespace SSA.V933cfb5a.Ref.Proofs

open Designated
open Designated.Ref hiding CJudg CEffAlg
open Designated.SC Nom SepAlg
open Vff77e904.Ref (CJudg CEffAlg)
open V5f8fd950.Ref (scTotCl)
open V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open SSA.Ref (CRuleD16)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : SSA.RAV.Over I.Mt Mem)

open V63e9a0d7.Ref (raRuns_validReg_sc raRuns_validLab_sc raRuns_roInvAtR)

section

variable {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T}

theorem raRunsTotClSafety_toRunsPart : V8360033b.Ref.Safety.Moded.ToRunsPart (raRunsTotClSafety R hSg) 𝓔 := by
  intro j hj
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact (raRuns_validReg_sc R).1 hj
    | tot => exact hj
  | lab μ L t M =>
    cases μ with
    | part => exact (raRuns_validLab_sc R).1 hj
    | tot => exact hj
  | eqReg b L r r' P => exact ⟨(raRuns_validReg_sc R).1 hj.1, (raRuns_validReg_sc R).1 hj.2⟩
  | eqLab b L t t' M => exact ⟨(raRuns_validLab_sc R).1 hj.1, (raRuns_validLab_sc R).1 hj.2⟩

theorem raTotCl_safeT (j : CJudg T 𝓔)
    (hj : V8360033b.Ref.CJudg.SafeT ((raRunsTotClSafety R hSg).rel .tot).toSafeRel j) :
    V8360033b.Ref.CJudg.SafeT (scTotCl T) j := by
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact hj
    | tot => exact (raTotCl_validReg_sc R).1 hj
  | lab μ L t M =>
    cases μ with
    | part => exact hj
    | tot => exact (raTotCl_validLab_sc R).1 hj
  | eqReg b L r r' P => exact hj
  | eqLab b L t t' M => exact hj

end

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.sound_ra (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → SatOrderIn (E b) 𝓔 Ax (scTotCl T) b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → DetSoundOrderIn (E b) (scTotCl T))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : Va743ddf4.Ref.CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemIn (raRunsTotClSafety R hSg) E :=
  V8360033b.Ref.CDerOn.soundIn (raRunsTotClSafety R hSg) E (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hnb
    (fun b hb => SatOrderIn.anti (raTotCl_safeT R hSg) (hLaw b hb)) hLe
    (fun b hb => DetSoundOrderIn.anti
      (fun {_ _ _ _ _ _} ht => (raTotCl_validReg_sc R).1 ht) (hDet b hb))
    hU hUN
    (fun _ _ => raRuns_roInvAtR)
    (raRunsTotClSafety_toRunsPart R hSg) h

end SSA.V933cfb5a.Ref.Proofs
