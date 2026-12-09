module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Checker.Defs
public import Silmaril.Computability.BusyBeaver.ZFC.Code.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Checker.Thms
import Silmaril.Proofs.Computability.BusyBeaver.ZFCCheckerCode

/-! # The explicit checker agrees with the numeric checker

Given an explicit axiom-leaf code, the explicit step and checker codes agree with
`checkStep` and `checkQuery` on every query, and the refutation test code supplies the
`RefutationTestCode` used by the explicit search code and table.
-/

public section

namespace Silmaril.Computability.BusyBeaver.ZFC.CheckerCode

open PartrecCode
open Silmaril.Logic.Halting.ZFC
open Silmaril.Logic.Halting.ZFC.Certificates

theorem step_eval (ax : AxiomLeafCode) (q : Godel.CheckQuery) :
    (step ax.code).eval (encQuery q) =
      Part.some (encOptList ((Godel.checkStep q).map (List.map encQuery))) :=
  Proofs.Computability.BusyBeaver.ZFC.CheckerCode.step_eval ax q

theorem checker_eval (ax : AxiomLeafCode) (q : Godel.CheckQuery) :
    (checker ax.code).eval (encQuery q) = Part.some (if Godel.checkQuery q then 1 else 0) :=
  Proofs.Computability.BusyBeaver.ZFC.CheckerCode.checker_eval ax q

theorem refutationTest_eval (ax : AxiomLeafCode) (code : Nat) :
    (refutationTest ax.code).eval code =
      Part.some (if Godel.coding.check code then 0 else 1) :=
  Proofs.Computability.BusyBeaver.ZFC.CheckerCode.refutationTest_eval ax code

/-- The refutation test code built from an explicit axiom-leaf code. -/
def AxiomLeafCode.toRefutationTest (ax : AxiomLeafCode) : RefutationTestCode :=
  ⟨refutationTest ax.code, refutationTest_eval ax⟩

/-- The compiled table halts exactly when native scoped ZFC derives bottom. -/
theorem AxiomLeafCode.searchTable_halts (ax : AxiomLeafCode) :
    ax.toRefutationTest.searchTable.Halts ↔ Provable .bot :=
  ax.toRefutationTest.searchTable_halts

end Silmaril.Computability.BusyBeaver.ZFC.CheckerCode
