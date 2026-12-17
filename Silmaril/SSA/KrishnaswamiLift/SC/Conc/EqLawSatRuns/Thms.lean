module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqLawSatRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Rules.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/EqLawSatRuns.lean`
at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. See `NOTICES/KrishnaswamiSSA`.
Silmaril adapts his theorem statements and proofs to the versioned imports. -/

public section

namespace SSA.V2cf150ea.SC.EqSemRuns

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- Satisfaction of the laws including thread laws implies satisfaction at flag `false`. -/
theorem Sat.mono {E : EqSemRuns T} {Es : EffSem I} {𝓔 : Vff77e904.Ref.CEffAlg T} {Ax : CAx T}
    (h : Vff77e904.SC.EqSemRuns.Sat E Es 𝓔 Ax true) :
    Vff77e904.SC.EqSemRuns.Sat E Es 𝓔 Ax false :=
  fun hl => h hl.thr

end SSA.V2cf150ea.SC.EqSemRuns
