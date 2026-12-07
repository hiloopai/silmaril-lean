module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Subst.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Substitution.Thms
import Silmaril.Proofs.Computability.BusyBeaver.ZFCSubstCode

/-! # The explicit substitution code agrees with raw-code substitution

Agreement holds for every raw formula code and every list of images, including malformed
codes and occurrences without an image.
-/

public section

namespace Silmaril.Computability.BusyBeaver.ZFC.SubstCode

open Silmaril.Logic.Halting.ZFC.Certificates

theorem subst_eval (code : Nat) (images : List Nat) :
    subst.eval (Nat.pair code (PartrecCode.encList images)) =
      Part.some (Encodable.encode (Godel.substCode images code)) :=
  Proofs.Computability.BusyBeaver.ZFC.SubstCode.subst_eval code images

end Silmaril.Computability.BusyBeaver.ZFC.SubstCode
