module

public import Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters.Check
public import Silmaril.Logic.ACL2.Standard.BitUpdate.Thms
import Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.PackedSetters

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters

open Standard Object

theorem evexByte0_equation (value packed : Object) :
    evexByte0 value packed =
      eval Source.evexByte0Formals Source.evexByte0 (by decide) ![value, packed] := rfl

theorem evexByte1_equation (value packed : Object) :
    evexByte1 value packed =
      eval Source.evexByte1Formals Source.evexByte1 (by decide) ![value, packed] := rfl

theorem vexByte0_equation (value packed : Object) :
    vexByte0 value packed =
      eval Source.vexByte0Formals Source.vexByte0 (by decide) ![value, packed] := rfl

theorem vexByte1_equation (value packed : Object) :
    vexByte1 value packed =
      eval Source.vexByte1Formals Source.vexByte1 (by decide) ![value, packed] := rfl

theorem byteFix_equation (x : Object) :
    loghead (integer 8) x = eval Source.byteFixFormals Source.byteFix (by decide) (fun _ => x) := rfl

theorem evexFix_equation (x : Object) :
    loghead (integer 32) x = eval Source.evexFixFormals Source.evexFix (by decide) (fun _ => x) := rfl

theorem vexFix_equation (x : Object) :
    loghead (integer 24) x = eval Source.vexFixFormals Source.vexFix (by decide) (fun _ => x) := rfl

theorem partInstall_equation (value packed width low : Object) :
    partInstallWidthLow value packed width low =
      eval Source.partInstallFormals Source.partInstall (by decide) ![value, packed, width, low] := rfl

theorem logmask_equation (width : Object) :
    logmask width = eval Source.logmaskFormals Source.logmask (by decide) (fun _ => width) :=
  logmask_eq width

theorem ifix_equation (x : Object) :
    x.ifix = eval Source.ifixFormals Source.ifix (by decide) (fun _ => x) :=
  Proofs.Logic.ACL2.X86Run.WithStep.PackedSetters.ifix_equation x

theorem nfix_equation (x : Object) :
    x.nfix = eval Source.nfixFormals Source.nfix (by decide) (fun _ => x) :=
  Proofs.Logic.ACL2.X86Run.WithStep.PackedSetters.nfix_equation x

end Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters
