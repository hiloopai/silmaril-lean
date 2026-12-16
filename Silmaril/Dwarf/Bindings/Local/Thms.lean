module

public import Silmaril.Dwarf.Bindings.Local.Defs
public import Silmaril.Dwarf.Bindings.Thms
import Silmaril.Proofs.Dwarf.Bindings.Local

/-! # Concrete local validation contracts -/

public section
namespace Silmaril.Dwarf.Bindings

theorem locationScope_iff (b : Binding) (pc : Nat) :
    (∃ s ∈ b.locationScope, s.Contains pc) ↔ (b.start.extent b.owner.code).Covers pc :=
  Proofs.Dwarf.Bindings.Local.locationScope_iff b pc

theorem validateLocal_iff (rows : Result (List Binding)) (key : Key)
    (storage : DieId → Result Location.Locations) (m : Location.Machine) (fb : Option Nat)
    (truth : Result (Observation Location.Expected)) :
    validateLocal rows key storage m fb truth = .ok () ↔ LocalCorrect rows key storage m fb truth :=
  Proofs.Dwarf.Bindings.Local.validateLocal_iff rows key storage m fb truth

end Silmaril.Dwarf.Bindings
end
