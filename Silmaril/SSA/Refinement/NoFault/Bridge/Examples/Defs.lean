module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.Refinement.NoFault.Examples.Thms

/-! Independent examples using **Neel Krishnaswami**'s token machine and
his SC pools from *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Refinement.NoFault.Examples

open Observations.Examples

/-- Fork with the empty resource for the child. Each branch makes a
temporary lock, destroys it and returns unit. -/
noncomputable def twoLocks : Program :=
  Tree.node ⟨.inr .fork, (PUnit.unit, PUnit.unit)⟩ fun _ => temporary

end SSA.Refinement.NoFault.Examples
