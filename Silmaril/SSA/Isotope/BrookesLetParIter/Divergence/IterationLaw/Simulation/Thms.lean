module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Comparison
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Observations

/-! # Ranked simulations from the iteration-law phase comparisons -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw

open Silmaril.Semantics.Brookes.Divergence

/-- The phase comparison relates both entries by store-uniform ranked
weak simulations. -/
theorem Comparison.At.bilateral {B X Y : Type} {p : Machine Store X B} {q : Machine Store Y B}
    {x : X} {y : Y} (h : Comparison.At (p := p) (q := q) x y) :
    Nonempty (Machine.Bilateral.{0,0,0,0,0} p x q y) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.bilateral h

/-- Use the shared ranked simulation interface for the two lowered entries. -/
theorem Compares.mutuallySimulates {B : Type} {p q : Lowered B} (h : Compares p q) :
    p.MutuallySimulates q := by
  obtain ⟨sim⟩ := Comparison.At.bilateral h
  exact ⟨⟨sim.forward, sim.forwardEntry⟩, ⟨sim.backward, sim.backwardEntry⟩⟩

/-- Bind the seed explicitly, then feed its returned value to the same body. -/
theorem loop_bindLoop_comparison {A B : Type}
    (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    Compares (loop seed body) (bindLoop seed body) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.loop_bindLoop_comparison seed body

theorem loop_bindLoop_mutuallySimulates {A B : Type}
    (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    (loop seed body).MutuallySimulates (bindLoop seed body) :=
  (loop_bindLoop_comparison seed body).mutuallySimulates

/-- Unfold the first body at the machine level, for any lowered seed and
body family. Both sides use the same body after feedback. -/
theorem loop_unfoldLoop_comparison {A B : Type}
    (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    Compares (loop seed body) (unfoldLoop seed body) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.loop_unfoldLoop_comparison seed body

theorem loop_unfoldLoop_mutuallySimulates {A B : Type}
    (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    (loop seed body).MutuallySimulates (unfoldLoop seed body) :=
  (loop_unfoldLoop_comparison seed body).mutuallySimulates

end Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw
