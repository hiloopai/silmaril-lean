module

public import Silmaril.SSA.AssertionFlowcharts.UnitAction.Thms
public import Silmaril.SSA.AssertionFlowcharts.PureLoop.Checks
public import Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Checks
public import Silmaril.SSA.AssertionFlowcharts.Partial.Checks
public import Silmaril.SSA.AssertionFlowcharts.Nested.Checks
public import Silmaril.SSA.AssertionFlowcharts.Divergence.Checks

/-! Closed examples in the port's judgement language. -/

namespace Silmaril.SSA.AssertionFlowcharts

open _root_.SSA Ref AssertionCompleteness UnitAction

example : unitActions (tick (Γ := [])) ∧ unitActions (skip (Γ := [])) :=
  ⟨⟨⟨rfl, rfl⟩, trivial⟩, trivial⟩

example : ¬ UnitAction.language.C3 heaps (specs heaps.model) heaps.eff :=
  not_C3 heaps heaps.eff

example : ∀ i, UnitAction.language.Valid i (Γ := []) (l := UnitAction.Exit) () tick skip () :=
  tick_valid

example (i : World) : Der (specs i.model) i.eff (.eqReg (.arr .unit .top .one)
    (realize i.model (tick (Γ := []))) (realize i.model skip) .top) :=
  (tick_discard i .top).choose

/-- Once divergence is possible, read-only alone cannot justify
discarding the region. -/
example (i : World) : ¬ Equivalent (stop (I := i.model) (Γ := [])) spin :=
  (unguarded_nonunique i.model).2

end Silmaril.SSA.AssertionFlowcharts
