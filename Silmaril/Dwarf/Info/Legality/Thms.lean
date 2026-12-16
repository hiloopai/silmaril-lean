module

public import Silmaril.Dwarf.Info.Legality.Defs
import Silmaril.Proofs.Dwarf.Info.Legality.Sibling
import Silmaril.Proofs.Dwarf.Info.Legality.Section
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

variable {inputs : List Input} {s : Input} {sup : List Supplement}

theorem decode_sound (ok : Legality.decode p inputs sup = .ok cat) :
    Certified p inputs sup cat :=
  Proofs.Dwarf.Info.Legality.decode_sound ok

/-- The index can be any complete interpretation of any supplied section. -/
theorem all_entries (ok : Certified p inputs sup cat) (hs : s ∈ inputs)
    (trace : s.Complete p idx) :
    ∀ u ∈ idx.units, Primary u ∧ ∀ d ∈ u.entries, EntryOK cat u d :=
  Proofs.Dwarf.Info.Legality.all_entries ok hs trace

/-- Works for all reference domains of the released resolver. -/
theorem resolved_start {id : UnitId} {r : Reference} {t : Target}
    (ok : Certified p inputs sup cat) (link : Resolved cat id r t) : AtEntry p inputs t :=
  Proofs.Dwarf.Info.Legality.resolved_start ok link

theorem sibling_target (ok : Certified p inputs sup cat) (hs : s ∈ inputs)
    (trace : s.Complete p idx) (hu : u ∈ idx.units) (hd : d ∈ u.entries)
    (ha : a ∈ d.attrs) (name : a.name = 0x01) :
    ∃ r x i, a.reference? = some r ∧ Sibling u d r x ∧
      Points u.header.id r i ∧ idx.atStart i = some (.event u.header.id x) :=
  Proofs.Dwarf.Info.Legality.sibling_target ok hs trace hu hd ha name

theorem type_target (ok : Certified p inputs sup cat) (hs : s ∈ inputs)
    (trace : s.Complete p idx) (hu : u ∈ idx.units) (hd : d ∈ u.entries)
    (ha : a ∈ d.attrs) (name : a.name = 0x49) :
    ∃ r t, a.reference? = some r ∧ Resolved cat u.header.id r t ∧ AtEntry p inputs t ∧
      t.die.tag ∈ typeTags t.owner.header.version ∧
      (u.header.id, d.pos) ≠ (t.owner.header.id, t.die.pos) :=
  Proofs.Dwarf.Info.Legality.type_target ok hs trace hu hd ha name

theorem signature_target (ok : Certified p inputs sup cat) (hs : s ∈ inputs)
    (trace : s.Complete p idx) (hu : u ∈ idx.units) (hd : d ∈ u.entries)
    (ha : a ∈ d.attrs) (name : a.name = 0x69) :
    ∃ sig n t, a.reference? = some (.signature sig) ∧
      Resolved cat u.header.id (.signature sig) t ∧ AtEntry p inputs t ∧
      t.owner.header.kind.primary = some (sig, n) ∧ t.die.pos = t.owner.header.id.start + n ∧
      t.die.tag = d.tag ∧ t.die.tag ∈ typeTags t.owner.header.version :=
  Proofs.Dwarf.Info.Legality.signature_target ok hs trace hu hd ha name

end Silmaril.Dwarf.Info.Legality
