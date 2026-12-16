module

public import Silmaril.Dwarf.Validation.Defs
import Silmaril.Proofs.Dwarf.Validation.Check

public section
namespace Silmaril.Dwarf.Validation

/-- A successful check is equivalent to the independent snapshot contract. -/
theorem check_iff (d : Debug) (w : Frame.Width) (m : Location.Machine) (key : Bindings.Key)
    (e : Expected) : check d w m key e = .ok () ↔ Correct d w m key e :=
  Silmaril.Proofs.Dwarf.Validation.check_iff d w m key e

end Silmaril.Dwarf.Validation
end
