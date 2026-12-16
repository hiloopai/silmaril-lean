module

public import Silmaril.Dwarf.Macros.Defs
import Silmaril.Proofs.Dwarf.Macros.Trace
import Silmaril.Proofs.Dwarf.Macros.Grammar

/-! # Import expansion and file-stack validation -/

public section
namespace Silmaril.Dwarf.Macros

/-- Every successful read has a complete byte derivation, and conversely. -/
theorem Rule.read_iff {α : Type} (g : Rule α) (c : Wire.Cursor) (x : α) (r : Wire.Cursor) :
    g.read c = .ok (x, r) ↔ g.Matches c x r :=
  Proofs.Dwarf.Macros.read_iff g c x r

/-- Whole-section equivalence, with no assumption of successful parsing. -/
theorem scanSection_iff (e : Wire.Endian) (p : Profile) (bs : ByteArray) (us : List Records) :
    scanSection e p bs = .ok us ↔ Encodes e p bs us :=
  Proofs.Dwarf.Macros.scanSection_iff e p bs us

theorem trace_iff (units : List MacroUnit) (root : Nat) (evs : List Event) :
    (∃ k, trace units root k = .ok evs) ↔ Expands units [.includeUnit root] evs :=
  Silmaril.Proofs.Dwarf.Macros.trace_iff units root evs

theorem balanced_iff (depth : Nat) (evs : List Event) :
    balanced depth evs = true ↔ Nested depth evs :=
  Silmaril.Proofs.Dwarf.Macros.balanced_iff depth evs

theorem validate_iff (actual expected : List Event) :
    validate actual expected = true ↔ Nested 0 actual ∧ actual = expected :=
  Silmaril.Proofs.Dwarf.Macros.validate_iff actual expected

end Silmaril.Dwarf.Macros
end
