module

import Silmaril.Prelude.Tokens.Thms

namespace Silmaril.KTokens.Tests

private def tokens : KTokens Char := KTokens.ofList ['a', 'b', 'c']
private def more : KTokens Char := tokens ++ KTokens.ofList ['d', 'e']

-- Existing slice tests (preserved)
example : more.size = 5 := by decide +kernel
example : more.get? 3 = some 'd' := by decide +kernel
example : more.get? 5 = none := by decide +kernel
example : (more.slice 2 2).toList = ['c', 'd'] := by decide +kernel
example : (more.slice 4 10).toList = ['e'] := by decide +kernel
example : (more.slice 6 10).toList = [] := by decide +kernel

-- Tree-guided take: kernel reduction at a few sizes/windows.
-- These exercise the windowAcc paths directly (empty, in-left, in-right, spans).
example : (more.take 3).toList = ['a', 'b', 'c'] := by decide +kernel
example : (more.take 0).toList = ([] : List Char) := by decide +kernel
example : (more.take 10).toList = ['a', 'b', 'c', 'd', 'e'] := by decide +kernel

-- Tree-guided drop
example : (more.drop 2).toList = ['c', 'd', 'e'] := by decide +kernel
example : (more.drop 0).toList = ['a', 'b', 'c', 'd', 'e'] := by decide +kernel
example : (more.drop 10).toList = ([] : List Char) := by decide +kernel

-- splitAt
example : (more.splitAt 2).1.toList = ['a', 'b'] := by decide +kernel
example : (more.splitAt 2).2.toList = ['c', 'd', 'e'] := by decide +kernel
example : (more.splitAt 0).1.toList = ([] : List Char) := by decide +kernel
example : (more.splitAt 0).2.toList = ['a', 'b', 'c', 'd', 'e'] := by decide +kernel

-- splice: replace middle window
private def replaced : KTokens Char := more.splice 1 3 (KTokens.ofList ['X', 'Y'])
example : replaced.toList = ['a', 'X', 'Y', 'e'] := by decide +kernel

-- splice: delete (empty replacement)
example : (more.splice 2 2 KTokens.empty).toList = ['a', 'b', 'e'] := by decide +kernel

-- splice: insert at beginning (count = 0 is insert)
example : (more.splice 0 0 (KTokens.ofList ['Z'])).toList = ['Z', 'a', 'b', 'c', 'd', 'e'] := by decide +kernel

-- Roundtrip: take n ++ drop n = id (baseline for window consistency)
example : more.take 3 ++ more.drop 3 = more := by decide +kernel

-- splitAt recovers take/drop
example : (more.splitAt 2).1 = more.take 2 := by decide +kernel
example : (more.splitAt 2).2 = more.drop 2 := by decide +kernel

end Silmaril.KTokens.Tests
