module

import Silmaril.Semantics.CallDominance.Thms
import Silmaril.Semantics.CallComponent.Thms

namespace Silmaril.Semantics.CallDominance.Examples

private inductive Fn where
  | start | middle | target
  deriving DecidableEq

private def calls : Fn → Fn → Prop
  | .start, .middle | .middle, .target | .target, .middle => True
  | _, _ => False

private def graph : CallComponent.Graph Fn Nat Unit :=
  ⟨[.start, .middle, .target],
    [⟨⟨.start, 0, ()⟩, [.middle], true⟩,
     ⟨⟨.middle, 1, ()⟩, [.target], false⟩,
     ⟨⟨.target, 2, ()⟩, [.middle], false⟩]⟩

example : Relation.TransGen calls Fn.middle Fn.middle :=
  .tail (.single (b := Fn.target) trivial) trivial

private theorem calls_covered : UpperBound calls graph.Potential := by
  intro src dst step
  apply (CallComponent.mem_potentialEdges graph src dst).mp
  cases src <;> cases dst <;> first | exact step.elim | decide

private theorem middle_dominates : Dominates calls Fn.start Fn.middle Fn.target := by
  refine ⟨.head (b := Fn.middle) trivial (.single trivial), ?_⟩
  intro vertices path
  cases path with
  | @cons _ next _ step tail =>
      have viaMiddle : next = .middle := by cases next <;> simp [calls] at step ⊢
      subst next
      exact List.mem_cons_of_mem _ tail.source_mem

/-- Calls can be recursive and keep the same reachable vertices. The open site
at `start` still admits a shortcut that bypasses `middle`. -/
example : UpperBound calls graph.Potential ∧
    Dominates calls Fn.start Fn.middle Fn.target ∧
    (∀ child, Reachable calls Fn.start child ↔ Reachable graph.Potential Fn.start child) ∧
    ¬ Dominates graph.Potential Fn.start Fn.middle Fn.target := by
  have sameReachable (child : Fn) :
      Reachable calls Fn.start child ↔ Reachable graph.Potential Fn.start child := by
    refine ⟨calls_covered.reachable, fun _ => ?_⟩
    cases child with
    | start => exact .refl
    | middle => exact .single trivial
    | target => exact middle_dominates.1
  have shortcut : graph.Potential .start .target :=
    (CallComponent.mem_potentialEdges graph .start .target).mp (by decide)
  have bypass : Bypasses graph.Potential Fn.start Fn.middle Fn.target :=
    ⟨[.start, .target], .cons shortcut .nil, by decide⟩
  exact ⟨calls_covered, middle_dominates, sameReachable, bypass.not_dominates⟩

/-- Adding a second entrance also contributes a bypass, with the calls fixed. -/
example : Bypasses (withRoot calls (fun n => n = .start ∨ n = .target))
    none (some Fn.middle) (some Fn.target) :=
  ⟨[none, some .target], .cons (next := some Fn.target) (Or.inr rfl) .nil, by decide⟩

end Silmaril.Semantics.CallDominance.Examples
