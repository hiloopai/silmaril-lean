module

public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Relocate

@[expose] public section

/-! # Location erasure: theorems

Relocating twice is relocating once (`relocModule_relocModule`). Hence *equality up to
locations* (`SameUpToLoc`) can be tested at any single location (`sameUpToLoc_iff`), and it is
an equivalence relation. Clients: a parser round trip, decompiler readback, and the
fragment-to-full inclusion compare full ASTs this way.
-/

namespace Silmaril.Wasm.Wax.Full

theorem relocInstr_relocInstr (l l' : Loc) (y : Instr Loc) :
    relocInstr l (relocInstr l' y) = relocInstr l y :=
  Relocate.Proofs.instr l l' y

theorem relocField_relocField (l l' : Loc) (f : ModuleField Loc) :
    relocField l (relocField l' f) = relocField l f :=
  Relocate.Proofs.moduleField l l' f

/-- **Relocation is absorbing**: the last location wins. -/
theorem relocModule_relocModule (l l' : Loc) (m : Module Loc) :
    relocModule l (relocModule l' m) = relocModule l m :=
  Relocate.Proofs.module l l' m

/-- Two full modules are equal up to source locations. -/
def SameUpToLoc (a b : Module Loc) : Prop :=
  relocModule ⟨0, 0⟩ a = relocModule ⟨0, 0⟩ b

/-- Equality up to locations can be checked at any location. -/
theorem sameUpToLoc_iff (l : Loc) {a b : Module Loc} :
    SameUpToLoc a b ↔ relocModule l a = relocModule l b :=
  ⟨fun h => by rw [← relocModule_relocModule l ⟨0, 0⟩ a, h, relocModule_relocModule],
   fun h => by
    unfold SameUpToLoc
    rw [← relocModule_relocModule ⟨0, 0⟩ l a, h, relocModule_relocModule]⟩

theorem sameUpToLoc_relocModule (l : Loc) (m : Module Loc) : SameUpToLoc (relocModule l m) m :=
  relocModule_relocModule _ _ _

theorem SameUpToLoc.equivalence : Equivalence SameUpToLoc :=
  ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩

end Silmaril.Wasm.Wax.Full
