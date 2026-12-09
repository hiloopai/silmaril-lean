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

theorem weaken_eval (scope code : Nat) :
    weaken.eval (Nat.pair scope code) = Part.some (Encodable.encode (Godel.weakenCode scope code)) :=
  Proofs.Computability.BusyBeaver.ZFC.SubstCode.weaken_eval scope code

theorem instantiate_eval (scope index body : Nat) :
    instantiate.eval (Nat.pair scope (Nat.pair index body)) =
      Part.some (Encodable.encode (Godel.instantiateCode scope index body)) :=
  Proofs.Computability.BusyBeaver.ZFC.SubstCode.instantiate_eval scope index body

theorem weakenContext_eval (scope : Nat) (context : List Nat) :
    weakenContext.eval (Nat.pair scope (PartrecCode.encList context)) =
      Part.some (PartrecCode.encOptList (Godel.weakenContext scope context)) :=
  Proofs.Computability.BusyBeaver.ZFC.SubstCode.weakenContext_eval scope context

end Silmaril.Computability.BusyBeaver.ZFC.SubstCode
