module

public import Silmaril.SSA.Refinement.NoFault.Thms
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

/-- A formula strictly larger than the stop post. Used only for stop. -/
def anyPart : PUnit → Set (Part ℕ World PUnit) := fun _ => Set.univ

/-- A terminal stop node with no names. -/
noncomputable def deposit : Program := Tree.node ⟨.inr .stop, PUnit.unit⟩ (fun _ => ⊥)

end SSA.Refinement.NoFault.Examples
