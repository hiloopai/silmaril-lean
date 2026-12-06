module

import Silmaril.Wasm.Wax.Full.Conditions.BlockCertificate
meta import Silmaril.Wasm.Wax.Full.Conditions.BlockCertificate

namespace Silmaril.Wasm.Wax.Full.Conditions.BlockCertificateTests

private def boolInfo : VarInfo := { kind := .bool }
private def prefixVars : Vars := []
private def appended : String × VarInfo := ("b", boolInfo)

example (hcert : FixedOutcomeBlockCertificate prefixVars appended [] 0
    (decode (prefixVars ++ [appended]) 0) []) :
    BlocksConstant
      (fun n => outcomes prefixVars [] (decode (prefixVars ++ [appended]) n))
      [blockIndices prefixVars 0] := by
  exact blocksConstant_of_fixed_outcomes prefixVars appended [] 0 hcert (by decide)

example (hcert : FixedOutcomeBlockCertificate prefixVars appended [] 0
    (decode (prefixVars ++ [appended]) 0) []) :
    greedyFrom (fun n => outcomes prefixVars [] (decode (prefixVars ++ [appended]) n))
        [] (blockIndices prefixVars 0) =
      greedyFrom (fun n => outcomes prefixVars [] (decode (prefixVars ++ [appended]) n))
        [] [combinations prefixVars * 0] := by
  exact greedy_block_of_fixed_outcomes prefixVars appended [] 0 [] hcert (by decide)

end Silmaril.Wasm.Wax.Full.Conditions.BlockCertificateTests
