module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Schema.Defs
public import Silmaril.Computability.BusyBeaver.ZFC.Code.Checker.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Thms
import Silmaril.Proofs.Computability.BusyBeaver.ZFCSchemaCode

/-! # The explicit axiom-leaf code and the closed refutation search

The schema, axiom-goal and axiom-leaf codes agree with `namedSchemaCode`, `axiomGoalCode` and
`checkAxiomCode` on every raw input. This supplies a value of `AxiomLeafCode`, hence a concrete
`RefutationTestCode`, search code and blank-start table, with no choice involved.
-/

public section

namespace Silmaril.Computability.BusyBeaver.ZFC.SchemaCode

open Silmaril.Logic.Halting.ZFC
open Silmaril.Logic.Halting.ZFC.Certificates

theorem schema_eval (k code : Nat) :
    schema.eval (Nat.pair k code) = Part.some (Encodable.encode (Godel.namedSchemaCode k code)) :=
  Proofs.Computability.BusyBeaver.ZFC.SchemaCode.schema_eval k code

theorem axiomGoal_eval (scope code : Nat) :
    axiomGoal.eval (Nat.pair scope code) =
      Part.some (Encodable.encode (Godel.axiomGoalCode scope code)) :=
  Proofs.Computability.BusyBeaver.ZFC.SchemaCode.axiomGoal_eval scope code

theorem axiomTest_eval (scope code goal : Nat) :
    axiomTest.eval (Nat.pair scope (Nat.pair code goal)) =
      Part.some (if Godel.checkAxiomCode scope code goal then 0 else 1) :=
  Proofs.Computability.BusyBeaver.ZFC.SchemaCode.axiomTest_eval scope code goal

/-- The explicit axiom-leaf code. -/
def axiomLeaf : CheckerCode.AxiomLeafCode := ⟨axiomTest, axiomTest_eval⟩

/-- The concrete test code for the exact refutation check. -/
def refutationTest : RefutationTestCode := axiomLeaf.toRefutationTest

/-- The concrete numerical search code. -/
def refutationSearchCode : Nat.Partrec.Code := refutationTest.searchCode

/-- The concrete blank-start table compiled by #6146 from the search code. -/
def refutationTable : TableCode := refutationTest.searchTable

/-- The search code evaluates on argument zero to the minimization of the exact check. -/
theorem refutationSearchCode_eval : refutationSearchCode.eval 0 = refutationSearch 0 :=
  refutationTest.searchCode_eval

/-- The concrete table halts on the blank tape exactly when native scoped ZFC derives bottom. -/
theorem refutationTable_halts : refutationTable.Halts ↔ Provable .bot :=
  axiomLeaf.searchTable_halts

end Silmaril.Computability.BusyBeaver.ZFC.SchemaCode
