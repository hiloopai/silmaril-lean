module

import Silmaril.Wasm.Wax.Full.Conditions.BlockCertificate
meta import Silmaril.Wasm.Wax.Full.Conditions.BlockCertificate

namespace Silmaril.Wasm.Wax.Full.Conditions.BlockCertificateTests

private def boolInfo : VarInfo := { kind := .bool }
private def prefixVars : Vars := [("a", boolInfo)]
private def appended : String × VarInfo := ("b", boolInfo)
private theorem cert : FixedOutcomeBlockCertificate prefixVars appended [] 0 [] [] := by
  constructor
  · rfl
  · intro k hk x r hx
    simp at hx

example :
    BlocksConstant
      (fun n => outcomes (prefixVars ++ [appended]) [] (decode (prefixVars ++ [appended]) n))
      [blockIndices prefixVars 0] := by
  exact blocksConstant_of_fixed_outcomes prefixVars appended [] 0 cert

example :
    greedyFrom (fun n => outcomes (prefixVars ++ [appended]) [] (decode (prefixVars ++ [appended]) n))
        [] (blockIndices prefixVars 0) =
    greedyFrom (fun n => outcomes (prefixVars ++ [appended]) [] (decode (prefixVars ++ [appended]) n))
        [] [combinations prefixVars * 0] := by
  exact greedy_block_of_fixed_outcomes prefixVars appended [] 0 [] cert

example : greedyFrom
    (fun n => outcomes (prefixVars ++ [appended]) [] (decode (prefixVars ++ [appended]) n))
    [] (blockIndices prefixVars 0) = ([[]], [0]) := by
  rw [greedy_block_of_fixed_outcomes prefixVars appended [] 0 [] cert]
  decide

example : greedyFrom
    (fun n => outcomes (prefixVars ++ [appended]) [] (decode (prefixVars ++ [appended]) n))
    [[]] (blockIndices prefixVars 0) = ([[]], []) := by
  rw [greedy_block_of_fixed_outcomes prefixVars appended [] 0 [[]] cert]
  decide

end Silmaril.Wasm.Wax.Full.Conditions.BlockCertificateTests
