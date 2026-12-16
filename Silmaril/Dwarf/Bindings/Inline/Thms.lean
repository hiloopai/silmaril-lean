module

public import Silmaril.Dwarf.Bindings.Inline.Defs
public import Silmaril.Dwarf.Bindings.Graph.Thms
import Silmaril.Proofs.Dwarf.Bindings.Inline

public section
namespace Silmaril.Dwarf.Bindings.Inline

variable {cat : Info.Catalog} {p : Info.Profile} {tables : LocalTables} {e : Evidence}

variable {s : Scope} {a : Info.Target} {b : Binding}

theorem node_sound {outer : Option Info.Target} (ok : node cat e s outer = .ok a) :
    Aligned cat e s outer a :=
  Proofs.Dwarf.Bindings.Inline.node_sound ok

theorem align_sound (ok : align cat e s = .ok a) : Path cat e s a :=
  Proofs.Dwarf.Bindings.Inline.align_sound ok

theorem project_sound {id : DieId} (ok : project cat p tables e id = .ok b) :
    b.entity.die = id ∧ Projection.Describes cat tables id b ∧ Attached cat e b :=
  Proofs.Dwarf.Bindings.Inline.project_sound ok

theorem active_iff (aligned : Path cat e s a) (pc : Nat) :
    s.Active pc ↔ Live e s pc :=
  Proofs.Dwarf.Bindings.Inline.active_iff aligned pc

theorem collect_complete {pin : Info.Target} {bs : List Binding}
    (ok : collect cat p tables pin e = .ok bs) : Complete cat p tables pin e bs :=
  Proofs.Dwarf.Bindings.Inline.collect_complete ok

end Silmaril.Dwarf.Bindings.Inline
end
