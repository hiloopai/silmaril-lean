module

public import Silmaril.Logic.ACL2.Recursive.Admitted.Defs
public import Silmaril.Logic.ACL2.OrdinalAdmission.Thms

public section

namespace Silmaril.Proofs.Logic.ACL2.Recursive.Admitted

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Recursive

variable {W : World} {M : Model W.signature}

theorem terminates (a : AdmittedBlock W) (size : CdrSize M.primitives) :
    OrdinalAdmission.Terminates a.block M (a.ordinalMeasure size) where
  valid _ := rfl
  decreases state :=
    (BlockCertificate.terminates size a.argument a.certificate a.accepted state).mono fun _ lt =>
      beq_iff_eq.mpr (Nat.compare_eq_lt.mpr lt)

end Silmaril.Proofs.Logic.ACL2.Recursive.Admitted
