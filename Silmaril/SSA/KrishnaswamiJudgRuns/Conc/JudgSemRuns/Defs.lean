module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.JudgSem.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSemRuns.lean
   Revision 49fd2e6a887431e970d0ac7d1bf321a7ff42da72.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-judg-runs.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- The safety clause of a judgement, on runs.  A typing of the partial mode is valid on runs; one
of the total mode is safe in the total mode, as in `CJudg.Safe`.  For an equation: both sides are
valid on runs. -/
def _root_.SSA.Ref.CJudg.SafeRuns : CJudg T 𝓔 → Prop
  | .reg .part L r P _ => (scRuns T).ValidReg L r P
  | .reg .tot L r P _ => CValidRegT L r P
  | .lab .part L t M => (scRuns T).ValidLab L t M
  | .lab .tot L t M => CValidLabT L t M
  | .eqReg _ L r r' P => (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P
  | .eqLab _ L t t' M => (scRuns T).ValidLab L t M ∧ (scRuns T).ValidLab L t' M

namespace CJudg
export _root_.SSA.Ref.CJudg (SafeRuns)
end CJudg

/-- The meaning of a judgement on runs, as far as it does not depend on an equality of thread
trees: the safety clause on runs, and the effect clause. -/
def _root_.SSA.Ref.CJudg.ValidRuns (Es : EffSem I) (j : CJudg T 𝓔) : Prop := j.SafeRuns ∧ j.Eff Es

end SSA.Designated.Ref

namespace SSA.Designated.Ref.CJudg
export _root_.SSA.Ref.CJudg (ValidRuns)
end SSA.Designated.Ref.CJudg
