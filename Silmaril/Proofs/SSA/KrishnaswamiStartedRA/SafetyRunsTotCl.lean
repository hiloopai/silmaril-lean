module

public import Silmaril.SSA.KrishnaswamiStartedRA.SafetyRunsTotCl.Defs
public import Silmaril.SSA.KrishnaswamiStartedSC.Conc.TotClSound.Defs

/-!
# Guarded RA judgements and standard soundness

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

theorem raRunsTotClSafety_safeIn_iff (j : CJudg T 𝓔) :
    j.SafeIn (raRunsTotClSafety R hSg) ↔ V933cfb5a.Ref.CJudg.Safe j := by
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact raRuns_validReg_sc R
    | tot => exact raTotCl_validReg_sc R
  | lab μ L t M =>
    cases μ with
    | part => exact raRuns_validLab_sc R
    | tot => exact raTotCl_validLab_sc R
  | eqReg b L r r' P => exact and_congr (raRuns_validReg_sc R) (raRuns_validReg_sc R)
  | eqLab b L t t' M => exact and_congr (raRuns_validLab_sc R) (raRuns_validLab_sc R)

theorem CJudg.semIn_raRunsTotCl {E : Bool → EqSemRuns T} {j : CJudg T 𝓔} :
    j.SemIn (raRunsTotClSafety R hSg) E ↔ V933cfb5a.Ref.CJudg.Sem E j := by
  cases j with
  | reg μ L r P ε => exact and_congr_left' (raRunsTotClSafety_safeIn_iff R hSg _)
  | lab μ L t M => exact and_congr_left' (raRunsTotClSafety_safeIn_iff R hSg _)
  | eqReg b L r r' P => exact Iff.rfl
  | eqLab b L t t' M => exact Iff.rfl

end

end SSA.V933cfb5a.Ref.Proofs
