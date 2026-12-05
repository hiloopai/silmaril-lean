module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Example.Certified.Thms

/-! # The nested cross-level regression as a native region sentence

`nestedEquation P`: the sentence of `regionInst` equating the nested region
`Example.nested` (an inner CFG whose block jumps back to the outer block) with
the direct exit `Example.direct`, over a primitive signature `P` on free type
codes.
-/

@[expose] public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Example

open Morphism.SSAIter.Example (nested direct exitT nested_typed direct_typed)

variable {α ε : Type}

/-- The native region equation `nested = direct`. -/
def nestedEquation (P : InstrSig (Ty α) ε) : RegionEquation P :=
  ⟨⟨0, .nil, 1, exitT α⟩, ⟨nested P.Instr, nested_typed⟩, ⟨direct P.Instr, direct_typed⟩⟩

end Silmaril.Isotope.Institution.Acyclic.Native.Example
