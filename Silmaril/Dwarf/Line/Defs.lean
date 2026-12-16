module

public import Silmaril.Dwarf.Line.Identity

/-!
# DWARF line number information

Use `decode` on a single contribution and `run` on compiler line IR.
Use `openUnit` for verified section selection from an ordinary compilation unit.
Use `checkUnit` with compiler evidence for independent source identity.
See [the Line guide](../../../docs/ssa/dwarf/line.md).
-/
