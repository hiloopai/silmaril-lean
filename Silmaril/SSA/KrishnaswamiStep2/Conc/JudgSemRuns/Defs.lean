module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.JudgSem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSemRuns.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- The safety clause of a judgement, on runs.  A typing of the partial mode is valid on runs; one
of the total mode is safe in the total mode, as in `CJudg.SafeByThread`.  For an equation: both sides are
valid on runs. -/
def CJudg.Safe : CJudg T 𝓔 → Prop
  | .reg .part L r P _ => (scRuns T).ValidReg L r P
  | .reg .tot L r P _ => CValidRegT L r P
  | .lab .part L t M => (scRuns T).ValidLab L t M
  | .lab .tot L t M => CValidLabT L t M
  | .eqReg _ L r r' P => (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P
  | .eqLab _ L t t' M => (scRuns T).ValidLab L t M ∧ (scRuns T).ValidLab L t' M

/-- The meaning of a judgement on runs, as far as it does not depend on an equality of thread
trees: the safety clause on runs, and the effect clause. -/
def CJudg.ValidRunsSeg (Es : EffSem I) (j : CJudg T 𝓔) : Prop := j.Safe ∧ j.EffSeg Es

end Ref

end SSA.Vff77e904
