module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Reloc

/-! # Condition occurrences commute with relocation

`occModule` (which is `collect`, and `Pipeline.openConds`, by `collect_eq_occModule`) lists a
module's conditions in source order. `relocModule l` moves every location to `l` and maps every
condition by `relocCond l`. The two walks visit the same positions, so
`occModule (relocModule l m) = (occModule m).map (relocCond l)` (`occModule_reloc`), and
condition-freeness is invariant under relocation (`occModule_reloc_eq_nil`). The instruction-level
statement is `occInstr_reloc`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Conditions

/-- An instruction's condition occurrences after relocation. -/
theorem occInstr_reloc (l : Loc) (y : Instr Loc) :
    occInstr (relocInstr l y) = (occInstr y).map (relocCond l) :=
  Proofs.Wasm.Wax.Full.Conditions.Reloc.occInstr_reloc l y

/-- **A module's condition occurrences after relocation.** -/
theorem occModule_reloc (l : Loc) (m : Module Loc) :
    occModule (relocModule l m) = (occModule m).map (relocCond l) :=
  Proofs.Wasm.Wax.Full.Conditions.Reloc.occModule_reloc l m

/-- **Condition-freeness is invariant under relocation.** -/
theorem occModule_reloc_eq_nil (l : Loc) (m : Module Loc) :
    occModule (relocModule l m) = [] ↔ occModule m = [] :=
  Proofs.Wasm.Wax.Full.Conditions.Reloc.occModule_reloc_eq_nil l m

end Silmaril.Wasm.Wax.Full.Conditions
