module

public import Silmaril.X86.BufferLeaf.IR.Defs
import Silmaril.Proofs.X86.BufferLeaf.IR

@[expose] public section

namespace Silmaril.X86.BufferLeaf.IR

/-- The load/BSWAP and BSWAP/store recipes have the required data effects. -/
theorem recipe_sound (r : Rule) : Implements (recipe r) r :=
  Silmaril.Proofs.X86.BufferLeaf.recipe_sound r

/-- A four-byte load/shift/OR description of the same get contract. -/
theorem shiftOrGet_sound : Implements shiftOrGet .get4 :=
  Silmaril.Proofs.X86.BufferLeaf.shiftOrGet_sound

end Silmaril.X86.BufferLeaf.IR
