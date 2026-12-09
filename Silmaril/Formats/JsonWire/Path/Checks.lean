module

import Silmaril.Formats.JsonWire.Defs
import Silmaril.Formats.JsonWire.Path.Thms

/-! Kernel-checked lookups on parsed RFC JSON. -/

namespace Silmaril.Formats.JsonWire.PathChecks

open Path
open scoped Silmaril.Formats.JsonWire.Path

-- Evaluate the indexed list views by their checked equations.
attribute [local cbv_eval] RawSyn.toList_nil RawSyn.toList_cons
  RawSyn.toEntries_objNil RawSyn.toEntries_objCons

private def read (text : String) : Option (Ast Decimal) :=
  parse? ⟨text.toUTF8⟩

private def sample : Option (Ast Decimal) :=
  read "[0,1,2,{\"hello\":[0,1,2,3,4,5,6,7]}]"

private def five : Ast Decimal := .scalar (some (.number ⟨false, 5, 0⟩))

example : ([3, "hello", 5] : Steps) = [.index 3, .key "hello", .index 5] := rfl

example : sample.map (fun root => resolve root [3, "hello", 5]) = some (.ok (some five)) := by cbv

example : sample.bind (fun root => get? root [3, "hello", 5]) = some five := by cbv

example : sample.map (fun root => resolve root [3, "hello", 8]) = some (.ok none) := by cbv
example : sample.map (fun root => resolve root [3, "missing"]) = some (.ok none) := by cbv
example : sample.map (fun root => resolve root [0, "hello"]) = some (.ok none) := by cbv
example : sample.map (fun root => resolve root ["3", "hello", 5]) = some (.ok none) := by cbv
example : sample.map (fun root => resolve root [3, 0]) = some (.ok none) := by cbv

private def numericKey : Option (Ast Decimal) := read "{\"0\":null}"

example : numericKey.map (fun root => resolve root ["0"]) = some (.ok (some (.scalar none))) :=
  by cbv
example : numericKey.map (fun root => resolve root [0]) = some (.ok none) := by cbv
example : numericKey.map (fun root => getD root ["0"] five) = some (.ok (.scalar none)) := by cbv
example : numericKey.map (fun root => getD root [0] five) = some (.ok five) := by cbv

private def duplicate : Option (Ast Decimal) :=
  read "{\"k\":null,\"\\u006b\":1,\"unique\":5}"

example : duplicate.map (fun root => resolve root ["k"]) = some (.error (.duplicateKey "k")) :=
  by cbv
example : duplicate.map (fun root => getD root ["k"] five) = some (.error (.duplicateKey "k")) :=
  by cbv
example : duplicate.map (fun root => resolve root ["unique"]) = some (.ok (some five)) := by cbv

example : (read "{\"\\uD83D\\uDE00\":5}").map (fun root => resolve root ["😀"]) =
    some (.ok (some five)) := by cbv

end Silmaril.Formats.JsonWire.PathChecks
