module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqLawSat.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.JudgSemRuns.Thms
public import Silmaril.SSA.RunCong.EqSemRunsRules.Thms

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

/-- (D11), on runs: each law holds of the relation at each part of its type.  If the typings that
an instance of a law has as premises are valid on runs and its two sides are valid on runs, their
denotations are equal at each part of the precondition. -/
def _root_.SSA.SC.EqSemRuns.Sat (E : EqSemRuns T) (Es : EffSem I) (𝓔 : CEffAlg T) (Ax : CAx T)
    (b : Bool) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ},
    SSA.RunOrder.Ref.CLaw 𝓔 Ax (fun j => j.ValidRuns Es) b L r r' P → (scRuns T).ValidReg L r P →
    (scRuns T).ValidReg L r' P → CEqRegRuns E L r r' P

end SSA.Designated.Ref

namespace SSA.Designated.SC.EqSemRuns
export _root_.SSA.SC.EqSemRuns (Sat)
end SSA.Designated.SC.EqSemRuns
