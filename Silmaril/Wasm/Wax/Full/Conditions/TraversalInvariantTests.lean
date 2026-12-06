module

import Silmaril.Wasm.Wax.Full.Conditions.TraversalInvariant
meta import Silmaril.Wasm.Wax.Full.Conditions.TraversalInvariant

namespace Silmaril.Wasm.Wax.Full.Conditions.TraversalInvariantTests

private def boolInfo : VarInfo := { kind := .bool }
private def prefixVars : Vars := [("a", boolInfo)]
private def appended : String × VarInfo := ("b", boolInfo)
private def condB : Cond := .var (.noLoc "b")

private theorem productionCert : FixedOutcomeBlockCertificate prefixVars appended [condB] 1
    [("b", .bool true)] [true] := by
  apply fixedOutcomeBlockCertificate_of_production_digit prefixVars appended [condB] 1
    [true]
  · decide
  · decide
  · rfl

example : Config.Extends [("b", .bool true)]
    (decode (prefixVars ++ [appended]) (1 + combinations prefixVars * 1)) := by
  apply config_extends_production_digit prefixVars appended 1 1
  · decide
  · decide
  · decide

example : greedyFrom
    (fun n => outcomes (prefixVars ++ [appended]) [condB]
      (decode (prefixVars ++ [appended]) n))
    [] (blockIndices prefixVars 1) = ([[true]], [2]) := by
  rw [greedy_block_of_fixed_outcomes prefixVars appended [condB] 1 [] productionCert]
  decide

example : greedyFrom
    (fun n => outcomes (prefixVars ++ [appended]) [condB]
      (decode (prefixVars ++ [appended]) n))
    [[true]] (blockIndices prefixVars 1) = ([[true]], []) := by
  rw [greedy_block_of_fixed_outcomes prefixVars appended [condB] 1 [[true]] productionCert]
  decide

end Silmaril.Wasm.Wax.Full.Conditions.TraversalInvariantTests
