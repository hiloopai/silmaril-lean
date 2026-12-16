module

public import Silmaril.SSA.AssertionIdeas.Allocation.Thms
public import Silmaril.SSA.AssertionIdeas.Calls.Thms
public import Silmaril.SSA.AssertionIdeas.Rules.Thms
public import Silmaril.SSA.AssertionIdeas.Worked.Thms

/-!
# Neel Krishnaswami's original assertion model

This entry point imports all four completeness targets and the
corrections, source translations and worked examples. See the
[topic guide](README.md).
-/

namespace Silmaril.SSA.AssertionIdeas

open AssertionPowerset

example (h : Heap Nat Nat) : Promotion.allocated Examples.count 12 5 h = ret 17 h := by
  rw [Examples.count_promoted]

example (x : Nat) :
    Out (Promotion.allocated Promotion.temporaryBlock () true) (Heap.empty : Heap Nat Bool) x Heap.empty := by
  rw [Promotion.with_temporary, Out, Heap.temporary_returns]
  exact ⟨rfl, rfl⟩

example (v : Nat) : ¬ Set.EqOn (Allocation.data.spec.run (Allocation.sample false) ((), v) ())
    (Allocation.data.spec.run (Allocation.sample true) ((), v) ()) {Heap.cell 5 0} :=
  fun eq => Allocation.distinguishes v (eq rfl)

example : ¬ Abstract.Der (Flow.skipContracts (Heap Nat Bool)).theory
    ((Flow.symbols Heap.empty).label Flow.once) ((Flow.symbols Heap.empty).label Flow.twice) :=
  (Flow.separates_A_C (Heap.empty : Heap Nat Bool)).2.2

end Silmaril.SSA.AssertionIdeas
