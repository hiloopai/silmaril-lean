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

example : ∃ k d, k < combinations prefixVars ∧ d < (regions boolInfo).length ∧
    0 = k + combinations prefixVars * d := by
  apply append_index_decompose prefixVars appended 0
  decide

example : ∃ k d, k < combinations prefixVars ∧ d < (regions boolInfo).length ∧
    7 = k + combinations prefixVars * d := by
  apply append_index_decompose prefixVars appended 7
  decide

example : (∃ k, k < combinations prefixVars ∧ 7 = k + combinations prefixVars * 1) ↔
    combinations prefixVars * 1 ≤ 7 ∧ 7 < combinations prefixVars * (1 + 1) := by
  apply append_block_index_interval_iff

#guard (List.range 4).map (fun k => decode (prefixVars ++ [appended]) (k + 4)) ==
  (List.range 4).map (fun k => decode prefixVars k ++ [("c", .bool true)])

#guard decode (prefixVars ++ [appended]) 0 ==
  decode prefixVars 0 ++ [("c", .bool false)]
#guard decode (prefixVars ++ [appended]) 7 ==
  decode prefixVars 3 ++ [("c", .bool true)]

end Silmaril.Wasm.Wax.Full.Conditions.MixedRadixTests
