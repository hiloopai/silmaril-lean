module

public import Silmaril.SSA.Refinement.UniformSwap.RankRuns.Thms
public import Silmaril.SSA.Refinement.UniformSwap.RankStandard.Thms

/-!
# A stronger interpretation of the revised standard equations

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.RunOrder.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.SC _root_.SSA.Designated.SC.Std
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open _root_.SSA.Designated.Ref.UniformSwap
open Nom Pool SepAlg Pool.PoolTraces.History
open scoped Pointwise ProdAlg

open _root_.SSA.Designated.Ref.RunUniformity

variable {A : Type} [DecidableEq A] [Infinite A] {R : Bool → CRuleD16 → Prop}

/-- Strengthen the author's revised five-observation equality. -/
noncomputable def rankedEq (A : Type) [DecidableEq A] [Infinite A] : EqSem (thr A) :=
  EqSem.ranked (thr A) equivariantD16 noInventD16 Heap.w1 localActD16

end SSA.RunOrder.SC.Std
