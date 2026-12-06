module

import Silmaril.Wasm.Wax.Full.Conditions.MixedRadix
meta import Silmaril.Wasm.Wax.Full.Conditions.MixedRadix

namespace Silmaril.Wasm.Wax.Full.Conditions.MixedRadixTests

private def boolInfo : VarInfo := { kind := .bool }
private def prefixVars : Vars := [("a", boolInfo), ("b", boolInfo)]
private def appended : String × VarInfo := ("c", boolInfo)

example : decode (prefixVars ++ [appended]) 6 =
    decode prefixVars 2 ++ [("c", .bool true)] := by
  simpa [prefixVars, boolInfo, appended, combinations, regions] using
    decode_append_digit prefixVars appended 2 1 (by decide) (by decide)

example : decode (prefixVars ++ [appended]) 4 =
    decode prefixVars 0 ++ [("c", .bool true)] := by
  simpa [prefixVars, boolInfo, appended, combinations, regions] using
    decode_append_block_first prefixVars appended 1 (by decide)

example : combinations prefixVars * 1 ≤ 3 + combinations prefixVars * 1 ∧
    3 + combinations prefixVars * 1 < combinations prefixVars * (1 + 1) := by
  apply append_block_index_interval
  decide

#guard (List.range 4).map (fun k => decode (prefixVars ++ [appended]) (k + 4)) ==
  (List.range 4).map (fun k => decode prefixVars k ++ [("c", .bool true)])

end Silmaril.Wasm.Wax.Full.Conditions.MixedRadixTests
