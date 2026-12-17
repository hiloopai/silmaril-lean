module

import Silmaril.SSA.RunCong.Interface.Thms
import Silmaril.SSA.RunCong.EqSemRunsRules.Thms
import Silmaril.SSA.RunJudgments.Transfer.Thms

/-! # Changing a loop while keeping its partial run type

Neel Krishnaswami's *ssa-v2*, refinement §4.15 rows 2 and 4.
Instantiate his typed loop rule at the concrete SC pool order, then
apply Silmaril's transfer of run effects (T4). See the
[current guide](../../../../../docs/ssa/ssa-v2/current.md#using-sc-congruence-on-runs).
-/

namespace SSA.Designated.SC
open SSA.Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  {T : ThrModel I.toInterpretation N} {Γ : Ctx S} {ξ : Comp Γ} {l k j : S.LTy}
  {L L' : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {J : LTyR T.parts Γ j}
  {s s' : CTm T Γ ξ l (.lab k)} {t t' : CTm T Γ ξ (.prod k j) (.lab j)}

-- Compare the exits at L and the rounds at K × J. The partial type
-- being transferred can promise a different output stoup L'.
private theorem transferLoop (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    (exit : PoolRelRuns.Lab L s s' K) (body : PoolRelRuns.Lab (.prod K J) t t' J) :
    RunEffects.Reserved.Lab .part L' (.fix s t) J ↔
      RunEffects.Reserved.Lab .part L' (.fix s' t') J := by
  have loops : PoolRelRuns.Lab L (.fix s t) (.fix s' t') J :=
    CEqLabRuns.fix (E := EqSemRuns.pool T he hi hw hl) exit body
  exact RunEffects.Judgment.lab_iff hw loops

end SSA.Designated.SC
