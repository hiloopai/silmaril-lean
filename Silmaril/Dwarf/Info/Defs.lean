module

public import Silmaril.Dwarf.Info.Strings

/-!
# DWARF units and debugging information entries

Use `decode` on each logical section, combine the units in a `Catalog`
and call `Catalog.checkLinks`. See the [Info guide](../../../docs/ssa/dwarf/info.md).
-/
