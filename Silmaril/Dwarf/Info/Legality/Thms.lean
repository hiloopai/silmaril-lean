module

public import Silmaril.Dwarf.Info.Legality.Defs
import Silmaril.Proofs.Dwarf.Info.Legality.Sibling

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

end Silmaril.Dwarf.Info.Legality
