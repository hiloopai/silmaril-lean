module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Defs
public import Silmaril.Computability.BusyBeaver.ZFC.Thms
public import Silmaril.Computability.BusyBeaver.Partrec.Thms
import Silmaril.Proofs.Computability.BusyBeaver.ZFCCode

/-! # The explicit search code agrees with the exact refutation search -/

public section

namespace Silmaril.Computability.BusyBeaver.ZFC

open Silmaril.Logic.Halting.ZFC

/-- The search code evaluates on argument zero to the minimization of the exact check. -/
theorem RefutationTestCode.searchCode_eval (test : RefutationTestCode) :
    test.searchCode.eval 0 = refutationSearch 0 :=
  Proofs.Computability.BusyBeaver.ZFC.searchCode_eval test

/-- The search code halts on argument zero exactly when native scoped ZFC derives bottom. -/
theorem RefutationTestCode.searchCode_dom (test : RefutationTestCode) :
    (test.searchCode.eval 0).Dom ↔ Provable .bot := by
  rw [test.searchCode_eval, refutationSearch_dom]

/-- The compiled table halts on the blank tape exactly when native scoped ZFC derives bottom. -/
theorem RefutationTestCode.searchTable_halts (test : RefutationTestCode) :
    test.searchTable.Halts ↔ Provable .bot :=
  (PartrecCompiler.compile_halts _).trans test.searchCode_dom

end Silmaril.Computability.BusyBeaver.ZFC
