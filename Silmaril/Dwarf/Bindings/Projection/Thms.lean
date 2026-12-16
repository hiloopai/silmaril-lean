module

public import Silmaril.Dwarf.Bindings.Projection.Defs
public import Silmaril.Dwarf.Bindings.Local.Thms
import Silmaril.Proofs.Dwarf.Bindings.Projection

/-! # Concrete local validation contracts -/

public section
namespace Silmaril.Dwarf.Bindings

open Projection

variable {cat : Info.Catalog} {tables : LocalTables} {t s : Info.Target}

theorem Projection.target_sound {id : DieId} (ok : target cat id = .ok t) :
    Info.AtDestination cat (.info id.object id.offset) t :=
  Proofs.Dwarf.Bindings.Projection.target_sound ok

theorem Projection.target_identity {id : DieId} (ok : target cat id = .ok t) : identity t = id :=
  Proofs.Dwarf.Bindings.Projection.target_identity ok

theorem Projection.code_sound {rs : Ranges} (ok : code tables t = .ok rs) :
    rs.Valid ∧ ∀ s ∈ rs, s.lo < 256 ^ t.owner.header.addressSize ∧
      s.hi ≤ 256 ^ t.owner.header.addressSize :=
  Proofs.Dwarf.Bindings.Projection.code_sound ok

theorem Projection.defining_sound (ok : defining t = .ok ()) :
    ∀ a, t.die.attribute 0x3c = some a → number a = .ok 0 :=
  Proofs.Dwarf.Bindings.Projection.defining_sound ok

theorem Projection.parent_sound (ok : parent cat t = .ok s) :
    ∃ pos, t.die.parent = some pos ∧ pos < t.die.pos ∧
      s.owner.header.id = t.owner.header.id ∧
      Info.AtDestination cat (.info t.owner.header.id.objectId pos) s :=
  Proofs.Dwarf.Bindings.Projection.parent_sound ok

theorem Projection.source_sound (ok : source cat t = .ok s) :
    (link t.die = .ok none ∧ s = t) ∨
    (∃ r, link t.die = .ok (some r) ∧ Info.Resolved cat t.owner.header.id r s ∧
      s.die.tag = sourceTag t.die ∧ identity t ≠ identity s ∧ link s.die = .ok none) :=
  Proofs.Dwarf.Bindings.Projection.source_sound ok

theorem Projection.owner_sound {n : Nat} {scope : Scope} (ok : owner cat tables n t = .ok scope) :
    OwnedBy cat tables t scope :=
  Proofs.Dwarf.Bindings.Projection.owner_sound ok

theorem projectLocal_sound {profile : Info.Profile} {id : DieId} {b : Binding}
    (ok : projectLocal cat profile tables id = .ok b) :
    (∀ u ∈ cat.units, u.WellFormed profile) ∧ Describes cat tables id b :=
  Proofs.Dwarf.Bindings.Projection.projectLocal_sound ok

theorem concreteStorage_sound
    {decode : Info.Target → Info.Attribute → Result Location.Locations}
    {id : DieId} {ls : Location.Locations}
    (ok : concreteStorage cat decode id = .ok ls) :
    ∃ t a, Info.AtDestination cat (.info id.object id.offset) t ∧
      ((t.die.attribute 2 = some a ∧ t.die.attribute 0x1c = none) ∨
       (t.die.attribute 2 = none ∧ t.die.attribute 0x1c = some a)) ∧ decode t a = .ok ls :=
  Proofs.Dwarf.Bindings.Projection.concreteStorage_sound ok

theorem validateDie_sound {profile : Info.Profile}
    {decode : Info.Target → Info.Attribute → Result Location.Locations} {id : DieId}
    {m : Location.Machine} {fb : Option Nat} {truth : Result (Observation Location.Expected)}
    (ok : validateDie cat profile tables decode id m fb truth = .ok ()) :
    (∀ u ∈ cat.units, u.WellFormed profile) ∧
    ∃ t b, Info.AtDestination cat (.info id.object id.offset) t ∧
      t.owner.header.addressSize = m.size.bytes ∧ Describes cat tables id b ∧
      LocalCorrect (.ok [b]) (.instanceId id) (concreteStorage cat decode) m fb truth :=
  Proofs.Dwarf.Bindings.Projection.validateDie_sound ok

end Silmaril.Dwarf.Bindings
end
