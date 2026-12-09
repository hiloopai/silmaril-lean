module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonCo.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Hb.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscDependencies.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscFenceDependencies.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint

/-- The table and queue of one receipt. AST and queue indices never cross
receipt boundaries. -/
structure Slice where
  cat : CatSource.Capture
  queue : Enumerator.Capture

structure Slices where
  verdict : Slice
  psc : Slice
  fence : Slice
  common : Slice

/-- Joint satisfaction in one algebra, with each assertion still evaluated
in its own attributed table. Not a claim about a single captured run. -/
structure Holds (s : Slices) (x : Extension) : Prop where
  ordinary : Reverse.Holds s.verdict.cat x
  hb : Hb.Holds s.verdict.cat x
  fr : Fr.Holds s.verdict.cat x
  mo : Mo.Holds s.verdict.cat x
  sbOther : PscDependencies.HoldsFamily s.psc.cat x "sb_neq_loc"
  scb : PscDependencies.HoldsFamily s.psc.cat x "scb"
  fence : PscFenceDependencies.Holds s.fence.cat x
  common : CommonCo.Holds s.common.cat x

/-- Structural, classification and source clock checks only, not root
truth. All slices use the same independently built `x` and Event order. -/
def check {n : Nat} (η : Cat.Env n) (e : V ≃ Fin n) (inverse : Fin n → Fin n) (x : Extension)
    (clock : Fin n → Int) (s : Slices) : Bool :=
  let c := s.verdict.cat
  let q := s.verdict.queue
  Reverse.indexed c q && checkSelector η inverse && checkSbRfLeaves c && checkRemainingLeaves c &&
  Hb.indexed c q && Hb.checkInputs η e && Hb.checkRank η e &&
  Fr.indexed c q && Mo.indexed c q && Fr.checkReads c x && Mo.checkOrdering η clock &&
  PscDependencies.indexed s.psc.cat s.psc.queue && PscFenceDependencies.indexed s.fence.cat s.fence.queue &&
  CommonCo.indexed s.common.cat s.common.queue && CommonCo.checkClocks x (clock ∘ e)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint
