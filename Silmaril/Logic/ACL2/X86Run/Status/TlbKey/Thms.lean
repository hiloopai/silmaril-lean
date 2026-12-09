module

public import Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.TlbKey

open Standard Object

theorem bitFix_equation (value : Object) :
    bitFix value = eval Source.bitFixFormals Source.bitFix (by decide) (fun _ => value) := rfl

theorem twoBitFix_equation (value : Object) :
    loghead (integer 2) value =
      eval Source.twoBitFixFormals Source.twoBitFix (by decide) (fun _ => value) := rfl

theorem vpnFix_equation (value : Object) :
    loghead (integer 36) value =
      eval Source.vpnFixFormals Source.vpnFix (by decide) (fun _ => value) := rfl

attribute [local irreducible] Rip.logapp bitFix Object.loghead

set_option maxRecDepth 4096 in
/-- The certified logical constructor agrees with the field-wise packing on all objects. -/
theorem key_equation (args : Fin 9 → Object) :
    construct (Fields.ofArguments args) = eval Source.keyFormals Source.key (by decide) args := rfl

/-- The generated fast wrapper delegates to the proved canonical constructor. -/
theorem fast_equation (args : Fin 9 → Object) :
    eval Source.fastFormals Source.fast (by decide) args =
      eval Source.keyFormals Source.key (by decide) args := key_equation args

end Silmaril.Logic.ACL2.X86Run.Status.TlbKey
