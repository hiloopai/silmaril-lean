module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Defs
import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Thms
import all Silmaril.Computability.BusyBeaver.ZFC.Defs

public section

namespace Silmaril.Proofs.Computability.BusyBeaver.ZFC

open Silmaril.Computability.BusyBeaver.ZFC

theorem searchCode_eval (test : RefutationTestCode) :
    test.searchCode.eval 0 = refutationSearch 0 := by
  rw [RefutationTestCode.searchCode, Silmaril.Computability.BusyBeaver.PartrecCode.searchZero_eval
    test.eval_eq]
  unfold refutationSearch
  congr 1
  funext n
  show _ = Part.some _
  cases Silmaril.Logic.Halting.ZFC.Certificates.Godel.coding.check n <;> rfl

end Silmaril.Proofs.Computability.BusyBeaver.ZFC
