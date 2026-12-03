module
import Silmaril.Prelude.PossibleString.Footprint.Thms
namespace Silmaril.PossibleString.Footprint.Tests
example : Footprint.support (Footprint.empty : Footprint Bool) = ∅ := Footprint.empty_support
example (start : Nat) : Footprint.restrict (Footprint.empty : Footprint Bool) start 0 = Footprint.empty := Footprint.restrict_zero _ _
example (origin i : Nat) (fp : Footprint Bool) : i ∈ Footprint.erase origin fp ↔ origin + i ∈ fp := Footprint.mem_erase _ _ _
end Silmaril.PossibleString.Footprint.Tests
