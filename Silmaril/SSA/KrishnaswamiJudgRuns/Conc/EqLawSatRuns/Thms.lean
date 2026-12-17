module

public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqLawSatRuns.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqLawSatRuns.lean
   Revision 49fd2e6a887431e970d0ac7d1bf321a7ff42da72.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-judg-runs.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- An `E` that satisfies the laws satisfies those that are not laws of threads. -/
theorem _root_.SSA.SC.EqSemRuns.Sat.mono {E : EqSemRuns T} {Es : EffSem I} {𝓔 : CEffAlg T}
    {Ax : CAx T} (h : E.Sat Es 𝓔 Ax true) : E.Sat Es 𝓔 Ax false :=
  fun hl => h hl.thr

end SSA.Designated.Ref

namespace SSA.SC.EqSemRuns.Sat
end SSA.SC.EqSemRuns.Sat

namespace SSA.Designated.SC.EqSemRuns.Sat
export _root_.SSA.SC.EqSemRuns.Sat (mono)
end SSA.Designated.SC.EqSemRuns.Sat
