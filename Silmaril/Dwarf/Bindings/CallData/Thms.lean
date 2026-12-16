module

public import Silmaril.Dwarf.Bindings.CallData.Defs
public import Silmaril.Dwarf.Bindings.Slice.Thms
import Silmaril.Proofs.Dwarf.Bindings.CallData

public section
namespace Silmaril.Dwarf.Bindings.CallData

variable {s : Transfer.Snapshot} {t : Info.Target} {facts : Evidence}

theorem check_sound {arg : Transfer.Argument} {fact : Result (Option Pointee)}
    (ok : check s t arg fact = .ok ()) : DataTrue s t arg fact :=
  Proofs.Dwarf.Bindings.CallData.check_sound ok

theorem arguments_sound {site : CallSite} {ts : List Info.Target} {args : List Transfer.Argument}
    (ok : arguments s facts site ts args = .ok ()) :
    Transfer.ArgumentsTrue s site ts args ∧
      ∀ pair ∈ ts.zip args, DataTrue s pair.1 pair.2 (facts pair.2.die) :=
  Proofs.Dwarf.Bindings.CallData.arguments_sound ok

theorem validate_sound {profile : Info.Profile} {pin : Info.Target} {key : CallKey}
    {truth : Result Transfer.Event} (ok : CallData.validate s profile pin key truth facts = .ok ()) :
    CallData.Correct s profile pin key truth facts :=
  Proofs.Dwarf.Bindings.CallData.validate_sound ok

end Silmaril.Dwarf.Bindings.CallData
end
