module

public import Silmaril.Dwarf.Bindings.Projection.Defs
public import Silmaril.Dwarf.Bindings.Local.Thms
public import Silmaril.Dwarf.Bindings.Inheritance.Thms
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

theorem Projection.direct_origin {id : DieId} (ok : callOrigin cat t = .ok (.direct id)) :
    ∃ a r s, t.die.attribute 0x7f = some a ∧ a.reference? = some r ∧
      Info.Resolved cat t.owner.header.id r s ∧ s.die.tag = 0x2e ∧ identity s = id :=
  Proofs.Dwarf.Bindings.Projection.direct_origin ok

theorem Projection.indirect_origin {id : DieId} (ok : callOrigin cat t = .ok (.indirect id)) :
    ∃ a r s, t.die.attribute 0x7f = some a ∧ a.reference? = some r ∧
      Info.Resolved cat t.owner.header.id r s ∧ s.die.tag ∈ [0x34, 0x05, 0x0d] ∧ identity s = id :=
  Proofs.Dwarf.Bindings.Projection.indirect_origin ok

theorem Projection.callAddress_sound {n pc : Nat} (ok : callAddress tables t n = .ok (some pc)) :
    ∃ a, t.die.attribute n = some a ∧ address tables t a = .ok pc ∧
      pc < 256 ^ t.owner.header.addressSize :=
  Proofs.Dwarf.Bindings.Projection.callAddress_sound ok

theorem projectCalls_sound {profile : Info.Profile} {ids : List DieId} {rows : List CallSite}
    (ok : projectCalls cat profile tables ids = .ok rows) :
    (∀ u ∈ cat.units, u.WellFormed profile) ∧ ValidCalls rows ∧
    rows.map CallSite.die = ids ∧ ∀ s ∈ rows, DescribesCall cat tables s.die s :=
  Proofs.Dwarf.Bindings.Projection.projectCalls_sound ok

theorem validate_projected_call {profile : Info.Profile} {ids : List DieId} {key : CallKey}
    {truth : Result CallObservation}
    (ok : validateCall (projectCalls cat profile tables ids) key truth = .ok ()) :
    ∃ rows site callee, rows.map CallSite.die = ids ∧ ValidCalls rows ∧
      Unique rows (fun s => key.matches s = true) site ∧
      DescribesCall cat tables site.die site ∧ site.origin = .direct callee ∧
      truth = .ok (site.observe callee) :=
  Proofs.Dwarf.Bindings.Projection.validate_projected_call ok

theorem Projection.coordinates_anchor {anchor : Anchor} {c : Coordinates}
    (ok : coordinates t anchor = .ok c) : c.anchor = anchor :=
  Proofs.Dwarf.Bindings.Projection.coordinates_anchor ok

theorem validatePoint_sound {α : Type} [DecidableEq α] {profile : Info.Profile}
    {anchor : Anchor} {policy : FilePolicy} {files : Info.UnitId → Nat → Result α}
    {withColumn : Bool} {truth : Result (SourcePoint α)}
    (ok : validatePoint cat profile anchor policy files withColumn truth = .ok ()) :
    ∃ t c p, Info.AtDestination cat (.info anchor.die.object anchor.die.offset) t ∧
      t.owner.WellFormed profile ∧ (policy = .dwarf5Primary → t.owner.header.version = .v5) ∧
      coordinates t anchor = .ok c ∧ c.Denotes policy (files t.owner.header.id) withColumn p ∧
      p.anchor = anchor ∧ truth = .ok p :=
  Proofs.Dwarf.Bindings.Projection.validatePoint_sound ok

end Silmaril.Dwarf.Bindings
end
