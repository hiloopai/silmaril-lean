module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Flip.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms

/-!
# Two ways to release a heap cell before divergence

Neel Krishnaswami, *ssa-v2*, concurrent refinement §4.5(ii).
These trees use the designated standard machine, including its real
choice instruction. The thread lift is `Tree.thrF`.
-/

@[expose] public section

namespace SSA.Refinement.DivergentChoice

open Designated.SC.Std

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Execute the standard free, then diverge. -/
noncomputable def freeBot (a : A) : (model A).T PUnit :=
  Tree.node (freeA a) fun _ => ⊥

/-- The example in §4.5(ii). The choice is a base action. -/
noncomputable def eitherCell (a b : A) : (model A).T PUnit :=
  (model A).flipS.oplus (freeBot a) (freeBot b)

end SSA.Refinement.DivergentChoice
