module

public import Silmaril.SSA.KrishnaswamiTotalMode.RA.Defs
public import Silmaril.SSA.KrishnaswamiTotalMode.SC.Defs

/-!
# Comparing RA and SC by judgement and mode

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/RA/SafetyRunsTotCl.lean` at
`1fa142a65bbc71a2af6027c6ee2c1b26ea4eb172`.
See the [RA guide](../../../../../docs/ssa/ssa-v2/krishnaswami-ra-total-mode.md).
-/

public section

namespace SSA.TotalMode.Ref.Proofs

open V63e9a0d7.Ref (raRuns_validReg_sc raRuns_validLab_sc)

open Designated
open Designated.Ref hiding CJudg CEffAlg
open Designated.SC Nom SepAlg
open V8360033b.Ref.Safety.Moded (ToRunsPart)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : SSA.RAV.Over I.Mt Mem)
  {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  {𝓔 : TotalMode.Ref.CEffAlg T}

theorem raRunsTotClSafety_safeIn_iff (j : CJudg T 𝓔) :
    j.SafeIn (raRunsTotClSafety R hSg) ↔ TotalMode.Ref.CJudg.Safe j := by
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
    j.SemIn (raRunsTotClSafety R hSg) E ↔ TotalMode.Ref.CJudg.Sem E j := by
  cases j with
  | reg μ L r P ε => exact and_congr_left' (raRunsTotClSafety_safeIn_iff R hSg _)
  | lab μ L t M => exact and_congr_left' (raRunsTotClSafety_safeIn_iff R hSg _)
  | eqReg b L r r' P => exact Iff.rfl
  | eqLab b L t t' M => exact Iff.rfl

theorem raRunsTotClSafety_toRunsPart : ToRunsPart (raRunsTotClSafety R hSg) 𝓔 := by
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
    (hj : TotalMode.Ref.CJudg.SafeT ((raRunsTotClSafety R hSg).rel .tot).toSafeRel j) :
    TotalMode.Ref.CJudg.SafeT (scTotCl T) j := by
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

end SSA.TotalMode.Ref.Proofs
