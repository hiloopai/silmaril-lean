module

public import Silmaril.ProofFormats.ACL2.Packages.Recursive.Defs
public import Silmaril.Logic.ACL2.OrdinalAdmission.Thms
import Silmaril.Proofs.ProofFormats.ACL2.Packages.Recursive

public section

namespace Silmaril.ProofFormats.ACL2.PackageRecursive

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Recursive

variable {W : World} {M : Model W.signature}

theorem Admitted.accepted (a : Admitted W) :
    BlockCertificate.Accepted a.lowered.block (a.lowered.measureArgument a.slot) a.blockCertificate :=
  Proofs.ProofFormats.ACL2.PackageRecursive.accepted a

/-- A verified CDR certificate gives termination under ACL2 O< for the finite
ordinal associated with the supplied carrier's CDR size. -/
theorem Admitted.terminates (a : Admitted W) (size : CdrSize M.primitives) :
    OrdinalAdmission.Terminates a.lowered.block M (a.ordinalMeasure size) :=
  Proofs.ProofFormats.ACL2.PackageRecursive.terminates a size

end Silmaril.ProofFormats.ACL2.PackageRecursive
