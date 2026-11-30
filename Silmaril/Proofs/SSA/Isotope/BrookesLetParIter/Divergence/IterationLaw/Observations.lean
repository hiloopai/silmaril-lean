module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Comparison
public import Silmaril.Semantics.Brookes.Divergence.Context.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Comparison
import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw

open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw
open Silmaril.Semantics.Brookes.Divergence

variable {B X Y : Type} {p : Machine Store X B} {q : Machine Store Y B}

private def forward (c : Comparison p q) : p.WeakSimulation q where
  Rank := Nat
  decrease := (· < ·)
  wellFounded := Nat.lt_wfRel.wf
  relates n x y := c.rel x y n
  step := by
    intro n x y next label s t related step realizes
    obtain ⟨middle, y', n', prep, matched, h⟩ := c.leftStep related step
    have one : q.Path (middle, s) [(label, (y', t))] (y', t) :=
      .cons matched realizes (.nil _)
    rcases prep with rfl | silent
    · exact ⟨n', y', _, one, by simp [Machine.Path.visible], h, by simp⟩
    · exact ⟨n', y', _, .cons silent rfl one, by simp [Machine.Path.visible, Label.trace], h, by simp⟩
  returns := by
    intro n x y b related ret s
    obtain ⟨y', prep, matched⟩ := c.leftReturn related ret
    rcases prep with rfl | silent
    · exact ⟨y', [], .nil _, rfl, matched⟩
    · exact ⟨y', [(Label.silent, (y', s))], .cons silent rfl (.nil _), rfl, matched⟩

private def backward (c : Comparison p q) : q.WeakSimulation p where
  Rank := Nat
  decrease := (· < ·)
  wellFounded := Nat.lt_wfRel.wf
  relates n y x := c.rel x y n
  step := by
    intro n y x next label s t related step realizes
    rcases c.rightStep related step with ⟨x', n', matched, h⟩ | ⟨rfl, n', smaller, h⟩
    · exact ⟨n', x', [(label, (x', t))], .cons matched realizes (.nil _),
        by simp [Machine.Path.visible], h, by simp⟩
    · change s = t at realizes
      subst t
      exact ⟨n', x, [], .nil _, rfl, h, fun _ => smaller⟩
  returns := by
    intro n y x b related ret s
    exact ⟨x, [], .nil _, rfl, c.rightReturn related ret⟩

public theorem bilateral {x : X} {y : Y}
    (h : Comparison.At (p := p) (q := q) x y) :
    Nonempty (Machine.Bilateral.{0,0,0,0,0} p x q y) := by
  obtain ⟨c, related⟩ := h
  exact ⟨⟨forward c, backward c, ⟨(0 : Nat), related⟩, ⟨(0 : Nat), related⟩⟩⟩

public theorem parallelEquivalent {x : X} {y : Y}
    (h : Comparison.At (p := p) (q := q) x y) : p.ParallelEquivalent x q y := by
  constructor <;> intro C ctx
  · obtain ⟨c, rel⟩ := comparisonPlug h ctx
    exact (forward c).observationsLE rel
  · obtain ⟨c, rel⟩ := comparisonPlug h ctx
    exact (backward c).observationsLE rel

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw
