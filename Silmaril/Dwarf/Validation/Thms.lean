module

public import Silmaril.Dwarf.Validation.Defs
import Silmaril.Proofs.Dwarf.Validation.Check

public section
namespace Silmaril.Dwarf.Validation

/-- A successful check is equivalent to the independent snapshot contract. -/
theorem check_iff (d : Debug) (w : Frame.Width) (m : Location.Machine) (key : Bindings.Key)
    (e : Expected) : check d w m key e = .ok () ↔ Correct d w m key e :=
  Silmaril.Proofs.Dwarf.Validation.check_iff d w m key e

theorem check_local (d : Debug) (w : Frame.Width) (m : Location.Machine) (key : Bindings.Key)
    (e : Expected) (ok : check d w m key e = .ok ()) :
    Bindings.validateLocal d.bindings key d.storage m (some e.frameBase) (.ok e.object) = .ok () :=
  Silmaril.Proofs.Dwarf.Validation.check_local d w m key e ok

end Silmaril.Dwarf.Validation
end
