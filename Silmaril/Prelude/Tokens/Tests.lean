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

-- Tree-guided take: exercise each traversal path (empty, in-left, in-right, spans).
-- These are correctness checks via kernel reduction, not performance benchmarks;
-- kernel reduction verifies agree with the denotation law but provides no wall-clock
-- timing (use a native benchmark for that).
example : (more.take 3).toList = ['a', 'b', 'c'] := by decide +kernel
example : (more.take 0).toList = ([] : List Char) := by decide +kernel
example : (more.take 10).toList = ['a', 'b', 'c', 'd', 'e'] := by decide +kernel

-- slice now implemented via windowAcc; toList_slice is the denotation law.
-- Same output as before, verifying the routing change preserves semantics.
example : (more.slice 1 3).toList = ['b', 'c', 'd'] := by decide +kernel
example : (more.slice 0 5).toList = ['a', 'b', 'c', 'd', 'e'] := by decide +kernel
example : (more.slice 4 10).toList = ['e'] := by decide +kernel
example : (more.slice 6 10).toList = [] := by decide +kernel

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
example : (more.take 3 ++ more.drop 3).toList = more.toList := by decide +kernel

-- splitAt recovers take/drop
example : (more.splitAt 2).1.toList = (more.take 2).toList := by decide +kernel
example : (more.splitAt 2).2.toList = (more.drop 2).toList := by decide +kernel

-- Tail and middle windows of increasing sizes (same-output check: slice = windowAcc path).
-- A 10-token sequence to cover more traversal nodes:
private def seq10 : KTokens Nat := KTokens.ofList (List.range 10)
example : (seq10.slice 7 5).toList = [7, 8, 9] := by decide +kernel   -- tail, truncated
example : (seq10.slice 3 4).toList = [3, 4, 5, 6] := by decide +kernel -- middle
example : (seq10.slice 0 10).toList = List.range 10 := by decide +kernel -- full
example : (seq10.take 4).toList = [0, 1, 2, 3] := by decide +kernel
example : (seq10.drop 7).toList = [7, 8, 9] := by decide +kernel

end Silmaril.KTokens.Tests
