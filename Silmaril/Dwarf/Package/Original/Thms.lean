module

public import Silmaril.Dwarf.Package.Original.Defs
public import Silmaril.Dwarf.Package.Catalog.Thms
import Silmaril.Proofs.Dwarf.Package.Original.Check

public section
namespace Silmaril.Dwarf.Package

variable {b : Bundle} {r : UnitRow} {sections : Sections}

/-- Original info and abbrev bytes and every resolved DIE string agree. -/
theorem Bundle.matchesOriginal_sound (h : b.matchesOriginal r sections) :
    r ∈ b.rows ∧ (b.localUnit r).SameBytes sections ∧
      (b.localUnit r).SameStrings sections :=
  Proofs.Dwarf.Package.Original.original h

end Silmaril.Dwarf.Package
