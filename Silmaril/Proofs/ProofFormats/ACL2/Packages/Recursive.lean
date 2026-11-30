module

public import Silmaril.ProofFormats.ACL2.Packages.Recursive.Defs
public import Silmaril.Logic.ACL2.OrdinalAdmission.Thms

public section

namespace Silmaril.Proofs.ProofFormats.ACL2.PackageRecursive

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Recursive
open Silmaril.ProofFormats.ACL2.PackageRecursive

variable {W : World} {M : Model W.signature}

theorem accepted (a : Admitted W) :
    BlockCertificate.Accepted a.lowered.block (a.lowered.measureArgument a.slot) a.blockCertificate := by
  intro n f
  have arity := memberArity f
  subst n
  have same : f = a.lowered.self := Subtype.ext (memberName f)
  subst f
  exact a.checked

theorem terminates (a : Admitted W) (size : CdrSize M.primitives) :
    OrdinalAdmission.Terminates a.lowered.block M (a.ordinalMeasure size) where
  valid _ := rfl
  decreases state :=
    (BlockCertificate.terminates size _ a.blockCertificate (accepted a) state).mono fun _ lt =>
      beq_iff_eq.mpr (Nat.compare_eq_lt.mpr lt)

end Silmaril.Proofs.ProofFormats.ACL2.PackageRecursive
