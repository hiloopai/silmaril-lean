module

public import Silmaril.Dwarf.Bindings.Globals.Defs
public import Silmaril.Dwarf.Bindings.Graph.Thms
import Silmaril.Proofs.Dwarf.Bindings.Globals

public section
namespace Silmaril.Dwarf.Bindings.Globals

variable {cat : Info.Catalog} {p : Info.Profile} {tables : LocalTables} {pin : Info.Target}

variable {rows : List Row} {b : Row} {key : Key}

theorem project_sound {t : Info.Target} (ok : project cat tables t = .ok b) :
    b.id = Projection.identity t ∧ Describes cat tables t b :=
  Proofs.Dwarf.Bindings.Globals.project_sound ok

theorem collect_complete (ok : collect cat p tables pin = .ok rows) :
    Complete cat p tables pin rows :=
  Proofs.Dwarf.Bindings.Globals.collect_complete ok

theorem find_sound {decl : Bool}
    (ok : find (collect cat p tables pin) decl key = .ok b) :
    ∃ xs, Complete cat p tables pin xs ∧ b.declaration = decl ∧
      Unique xs (fun r => r.matches decl key = true) b :=
  Proofs.Dwarf.Bindings.Globals.find_sound ok

theorem find_ambiguous {decl : Bool} (ok : collect cat p tables pin = .ok rows) :
    find (.ok rows) decl key = .error .ambiguous ↔
      ∃ a ∈ rows, ∃ b ∈ rows, a.matches decl key = true ∧ b.matches decl key = true ∧ a ≠ b :=
  Proofs.Dwarf.Bindings.Globals.find_ambiguous ok

theorem validate_sound {src : SectionInputs} {mode : Constant.Mode} {m : Location.Machine}
    {truth : Result Event} (ok : Globals.validate cat p src pin key mode m truth = .ok ()) :
    Globals.Correct cat p src pin key mode m truth :=
  Proofs.Dwarf.Bindings.Globals.validate_sound ok

end Silmaril.Dwarf.Bindings.Globals
end
