module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.ReadBinding.Guard.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected

open ExactRf ExactRf.Semantics
open GuardBinding.Semantics.Decision (lv bv wireName condition decisionValue)

theorem guardActivationProof {e : Execution} (b : ReadBinding e 0)
    {c : ExactRf.Capture} {g : GuardBinding.Capture} {v : Valuation} {lo hi cmp z : Int}
    (h : GuardPremises c g v lo hi cmp z) :
    eval v e.ast 40 b.primitive.term = some (.loadedInt (.specified z)) ∧
      v.act 3 = decide (z = cmp) ∧ v.act 4 = !decide (z = cmp) := by
  have load : GuardBinding.Semantics.observe v.guard (lv (readValueName 0)) = some (.loaded (.specified z)) := by
    change some (GuardBinding.Semantics.Value.loaded (primitive v 0)) = _
    rw [h.specified]
  have hd := decisionValue h.scope v.guard h.queued h.bounds h.low h.high h.inRange h.compared load
  rw [h.scope.2.1] at hd
  have bit : v.guard.bool (wireName condition) = decide (z = cmp) := by
    change some (GuardBinding.Semantics.Value.bool (v.guard.bool (wireName condition))) = _ at hd
    simpa using hd
  have yes := guard_of_clause c v 3 h.yesShape h.yesSat
  have no := guard_of_clause c v 4 h.noShape h.noSat
  change v.act 3 = v.guard.bool (wireName condition) at yes
  change v.act 4 = !v.guard.bool (wireName condition) at no
  have read := (b.realizes_of_clause c v h.valueShape h.valueSat).2.1
  rw [h.specified] at read
  exact ⟨read,yes.trans bit,no.trans (congrArg Bool.not bit)⟩

theorem eventGuardProof {e : Execution} {i : Event} (b : EventGuardBinding e i) (v : Valuation) :
    eval v e.ast 40 b.source.guardTerm = some (.bool (v.act i.val)) := by
  have he : evalTree v e.ast 39 (ev i) = some (.event i.val) := by
    change apply v "constructor" (wireName (PointerSupport.eventName i.val)) event [] = _
    simp [apply,PointerSupport.Semantics.eventIdExact _ i.isLt]
  have eventEval := (evalMatched v e.ast 39 _ _ b.eventTerm).trans he
  refine (evalMatched v e.ast 40 _ _ b.guardTerm).trans ?_
  simp only [ExactRf.guard, ua, app, evalTreeWith, Source.eventRef, List.mapM_cons, List.mapM_nil,
    eventEval, bind, Option.bind, pure]
  rfl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
