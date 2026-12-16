module

public import Silmaril.Dwarf.Bindings.Constants.Thms
public import Silmaril.Dwarf.Bindings.Local.Thms
public import Silmaril.Dwarf.Bindings.Projection.Thms
public import Silmaril.Dwarf.Bindings.Sections.Thms
public import Silmaril.Dwarf.Bindings.Transfer.Thms
public import Silmaril.Dwarf.Frame.Thms
public import Silmaril.Dwarf.Info.Framing.Thms
public import Silmaril.Dwarf.Info.GnuViews.Thms
public import Silmaril.Dwarf.Info.Legality.Thms
public import Silmaril.Dwarf.Info.Packed.Thms
public import Silmaril.Dwarf.Info.Thms
public import Silmaril.Dwarf.Line.Thms
public import Silmaril.Dwarf.Location.Control.Thms
public import Silmaril.Dwarf.Location.Thms
public import Silmaril.Dwarf.Macros.Thms
public import Silmaril.Dwarf.Names.Thms
public import Silmaril.Dwarf.Package.Thms
public import Silmaril.Dwarf.Tables.Thms
public import Silmaril.Dwarf.Types.Entries.Thms
public import Silmaril.Dwarf.Types.Signatures.Thms
public import Silmaril.Dwarf.Types.Thms
public import Silmaril.Dwarf.Validation.Thms
public import Silmaril.Dwarf.Wire.Thms
public import Silmaril.Dwarf.Wire.Writer.Thms

/-!
# DWARF 4 and 5

The [feature review](../docs/ssa/dwarf/features.md) cross-references
the consumer and producer profiles, their proof obligations and tests.
The [closure audit](../tests/dwarf/Axioms.lean) follows every topic
exported here, including its non-public proof dependencies.
Executables can import individual definitions without this proof closure.
-/
