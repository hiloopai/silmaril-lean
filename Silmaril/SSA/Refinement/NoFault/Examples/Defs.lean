module

public import Silmaril.SSA.Refinement.NoFault.Posts.Thms
public import Silmaril.SSA.Refinement.Observations.Examples.Thms

/-! A separation on **Neel Krishnaswami**'s SC pools and token machine.
Independent example for *ssa-v2*, `notes/concurrent/refinement.md` §4.11.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Refinement.NoFault.Examples

open Observations.Examples

/-- Both parent and child return unit. The precondition of the fork gives
the child the empty part. Neither return is a local fault. -/
noncomputable def twoReturns : Program :=
  Tree.node ⟨.inr .fork, (PUnit.unit, PUnit.unit)⟩ fun _ => Tree.ret PUnit.unit

end SSA.Refinement.NoFault.Examples
