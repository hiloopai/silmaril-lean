module

public import Silmaril.Dwarf.Package.Units.Defs
public import Silmaril.Dwarf.Package.Partitions.Thms
import Silmaril.Proofs.Dwarf.Package.Units.View

public section
namespace Silmaril.Dwarf.Package

variable {l : Local} {a b : Info.Attribute} {u : Info.DebugUnit} {base : Nat}
  {src : Input} {d : Directory} {key : Key} {p : Info.Profile} {r : UnitRow}

/-- Literalized strings denote exactly the bytes resolved inside the partition. -/
theorem Local.attribute?_string (h : l.attribute? a = some b)
    (hs : (Info.formClasses .v5 a.form).contains .string)
    (hf : a.form ≠ 0x17) :
    ∃ bs, b = ⟨a.name, 0x08, .octets bs⟩ ∧ Info.StringValue l.info l.raw a bs :=
  Proofs.Dwarf.Package.Units.string h hs hf

/-- A section pointer selects a supported local column and an in-bounds byte. -/
theorem Local.attribute?_offset (h : l.attribute? a = some b) (hf : a.form = 0x17) :
    ∃ off cls s pos, a.value = .unsigned off ∧
      Info.attributeClass .standard .v5 a.name a.form = some cls ∧ destination cls = some s ∧
      l.directory.translate? l.key ⟨s, off⟩ 1 = some pos ∧
      b = { a with value := .unsigned pos.value } :=
  Proofs.Dwarf.Package.Units.offset h hf

/-- The view preserves unit kind and the exact order of translated entries. -/
theorem Local.view?_entries (h : l.view? base = some u) :
    ∃ pos, l.directory.translate? l.key ⟨.abbrev, l.raw.header.abbrevOffset⟩ 1 = some pos ∧
      u.header = { l.raw.header with id.start := base, stop := base + l.raw.header.stop,
                                      abbrevOffset := pos.value } ∧
      l.raw.entries.mapM (l.die? base) = some u.entries :=
  Proofs.Dwarf.Package.Units.view h

/-- The index key identifies the real split header, with original Info byte evidence. -/
theorem readUnit_sound (h : readUnit src d p key = .ok r) : r.key = key ∧ r.Backed src d p :=
  Proofs.Dwarf.Package.Units.original h

end Silmaril.Dwarf.Package
