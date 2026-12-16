module

public import Silmaril.Dwarf.Info.Legality.Defs
import Silmaril.Proofs.Dwarf.Info.Legality.Sibling
import Silmaril.Proofs.Dwarf.Info.Legality.Targets

/-! # Target and sibling contracts for DWARF entries -/

public section
namespace Silmaril.Dwarf.Info.Legality

variable {n : Nat} {xs : List Event} {x : Event} {d : Die} {u : DebugUnit} {r : Reference}

theorem following_iff : following n xs = some x ↔ Following n xs x :=
  Proofs.Dwarf.Info.Legality.following_iff

theorem sibling_sound (ok : sibling u d r = .ok x) : Sibling u d r x :=
  Proofs.Dwarf.Info.Legality.sibling_sound ok

variable {p : Profile} {e : Wire.Endian} {sections : Sections} {obj : Nat} {sp : Space}
variable {idx : Traversal.Index}

/-- The referenced boundary belongs to this unit, even for a null sibling. -/
theorem sibling_start (bytes : Traversal.Complete p e sections obj sp idx) (hu : u ∈ idx.units)
    (rel : Sibling u d r x) :
    ∃ i, Points u.header.id r i ∧ idx.atStart i = some (.event u.header.id x) :=
  Proofs.Dwarf.Info.Legality.sibling_start bytes hu rel

variable {cat : Catalog} {a : Attribute}

theorem check_sound (ok : check cat = .ok ()) : Legal cat :=
  Proofs.Dwarf.Info.Legality.check_sound ok

theorem reference_target (ok : AttributeOK cat u d a) (need : NeedsReference u a)
    (other : a.name ≠ 0x01) :
    ∃ r t, a.reference? = some r ∧ Resolved cat u.header.id r t ∧ Role u d a t :=
  Proofs.Dwarf.Info.Legality.reference_target ok need other

theorem imported_unit (ok : EntryOK cat u d) (tag : d.tag = 0x3d) :
    ∃ a ∈ d.attrs, ∃ r t, a.name = 0x18 ∧ a.reference? = some r ∧
      Resolved cat u.header.id r t ∧ t.owner.header.id ≠ u.header.id ∧
      t.owner.header.kind ∈ [.compile, .partialUnit] ∧ t.die = t.owner.root :=
  Proofs.Dwarf.Info.Legality.imported_unit ok tag

end Silmaril.Dwarf.Info.Legality
