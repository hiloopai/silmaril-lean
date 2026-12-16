module

import Silmaril.SSA.BaseS7.Thms
import Silmaril.SSA.BasePreservation.RootBeta.Thms
import Silmaril.SSA.BasePreservation.Coarse.Thms

/-! Compose root rewrites in Neel Krishnaswami's base judgment.
Each client stays in one equation table throughout. -/

open SSA SSA.Nom SSA.Std SSA.Ref SSA.RuleCorrespondence SSA.BasePreservation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {i : sig.LTy}
  {m : Mode} {L : LTyR (model N) Γ i} {P : Assn (model N) Γ} {ε : Fx}
  {s : RTm (model N) Γ i .reg}

local notation "E" => HeapTypicality.effects N

/-- A value contraction may expose a store. The unrestricted
β result feeds the action rule directly, retaining even the total grade. -/
example (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (r : RTm (model N) Γ i .reg)
    (step : RootBeta.ValueStep s (.op SEOp.write (.pair a v) r.wk))
    (d : Der (baseSpecs N) E (.reg .tot L s P ε)) :
    let t := RTm.exhale .unit (ptAny a).wk (.inhale .unit (pt a v).wk.wk r.wk.wk)
    Der (baseSpecs N) E (.reg .tot L t P ε) ∧ Der (baseSpecs N) E (.eqReg L s t P) := by
  obtain ⟨store, h⟩ := step.contract d
  obtain ⟨refill, e⟩ := BaseS7.action (.writeRefill a v r) store
  exact ⟨refill, .transReg h e⟩

/-- For the original contracts, a unit observation exposed by β needs
no separate enabledness or functionality hypothesis. -/
example {Q : Assn (model N) (.unit :: Γ)} {r : RTm (model N) (.unit :: Γ) i .reg}
    (step : RootBeta.ValueStep s (.observe .unit Q r))
    (d : Der (specs N) E (.reg m L s P ε)) :
    Der (specs N) E (.reg m L (r.subst₁ .unit) P ε) ∧ Der (specs N) E (.eqReg L s (r.subst₁ .unit) P) := by
  obtain ⟨head, h⟩ := step.contract d
  obtain ⟨tail, e⟩ := Coarse.contract_unit head
  exact ⟨tail, .transReg h e⟩

#check SSA.BasePreservation.Coarse.reverse
#check SSA.BasePreservation.RootBeta.Test.no_typing
