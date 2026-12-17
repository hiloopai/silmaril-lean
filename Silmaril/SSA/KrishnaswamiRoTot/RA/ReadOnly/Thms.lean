module

public import Silmaril.SSA.KrishnaswamiStartedRA.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.TotClSound.Thms

/-!
# Total read-only invariance under erasure

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/RA/SafetyRunsTotCl.lean` at `8f0221eb387cd6d8c28889dfcb8d7a257952d98c`.
See the [RA guide](../../../../../docs/ssa/ssa-v2/krishnaswami-ro-tot-ra.md) for the rule sets and names.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated Designated.Ref Designated.SC Nom SepAlg

export V933cfb5a.Ref (raTotCl raSectTotCl raTotCl_validAt_iff raTotClSafety raRunsTotClSafety
  raTotCl_validReg_sc raTotCl_validLab_sc raRunsTotClSafety_safeIn_iff raRunsTotClSafety_toRunsPart
  raTotCl_safeT scTotCl_validRuns_exit scTotCl_run_tripleTotal_ra raTotCl_run_tripleTotal_ra)

namespace CJudg
export V933cfb5a.Ref.CJudg (semIn_raRunsTotCl)
end CJudg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : SSA.RAV.Over I.Mt Mem)

/-- Apply SC total read-only invariance to the erased region. The stoup is
lockset-free at every environment and exit value. The two extra assertions are arbitrary. -/
theorem raTotCl_roInvTotAtR : SafeRel.RoInvTotAtR (raTotCl R T) :=
  fun hv he hro hlf φ => (raTotCl_validReg_sc R).2
    (scTotCl_roInvTotAtR (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
      (mach_localAct_of_over R) ((raTotCl_validReg_sc R).1 hv) he hro hlf φ)

end SSA.V029ee33c.Ref
