module

public import Silmaril.Dwarf.Info.Signature
public import Silmaril.Dwarf.Info.Payload.Defs

/-!
# DWARF units and debugging information entries

Use `decode` on each logical section, combine the units in a `Catalog`
and call `Catalog.checkLinks`. Use `Context` for strings and signature comparisons.
See the [Info guide](../../../docs/ssa/dwarf/info.md).
-/
