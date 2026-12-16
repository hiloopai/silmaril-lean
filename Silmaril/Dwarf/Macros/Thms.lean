module

public import Silmaril.Dwarf.Macros.Defs
import Silmaril.Proofs.Dwarf.Macros.Trace

/-! # Import expansion and file-stack validation -/

public section
namespace Silmaril.Dwarf.Macros

theorem balanced_iff (depth : Nat) (evs : List Event) :
    balanced depth evs = true ↔ Nested depth evs :=
  Silmaril.Proofs.Dwarf.Macros.balanced_iff depth evs

theorem validate_iff (actual expected : List Event) :
    validate actual expected = true ↔ Nested 0 actual ∧ actual = expected :=
  Silmaril.Proofs.Dwarf.Macros.validate_iff actual expected

end Silmaril.Dwarf.Macros
end
