module

public import Silmaril.Dwarf.Bindings.Slice.Defs
public import Silmaril.Dwarf.Bindings.Graph.Thms
import Silmaril.Proofs.Dwarf.Bindings.Slice

public section
namespace Silmaril.Dwarf.Bindings.Slice

variable {cat : Info.Catalog} {p : Info.Profile} {tables : LocalTables} {pin : Info.Target}

variable {rows : Rows} {b : Binding} {pc : Nat} {key : Key}

theorem project_sound {id : DieId} (ok : project cat p tables id = .ok b) :
    b.entity.die = id ∧ Projection.Describes cat tables id b ∧ Linked cat b :=
  Proofs.Dwarf.Bindings.Slice.project_sound ok

theorem collect_complete (ok : collect cat p tables pin = .ok rows) :
    Complete cat p tables pin rows :=
  Proofs.Dwarf.Bindings.Slice.collect_complete ok

theorem findLocal_sound (ok : findLocal cat p tables pin pc key = .ok b) :
    ∃ xs, Complete cat p tables pin xs ∧ Unique xs.locals (Binding.Matches pc key) b ∧
      Linked cat b ∧ b.owner.Active pc :=
  Proofs.Dwarf.Bindings.Slice.findLocal_sound ok

theorem findLocal_ambiguous (ok : collect cat p tables pin = .ok rows) :
    findLocal cat p tables pin pc key = .error .ambiguous ↔
      ∃ a ∈ rows.locals, ∃ b ∈ rows.locals,
        Binding.Matches pc key a ∧ Binding.Matches pc key b ∧ a ≠ b :=
  Proofs.Dwarf.Bindings.Slice.findLocal_ambiguous ok

end Silmaril.Dwarf.Bindings.Slice
end
