module

import Silmaril.Numeric.Expansion.Integration.Packed.Thms

/-! Packed residuals, exact cancellation, endpoint guards and rejection. -/

namespace Silmaril.Numeric.Expansion.Integration.Packed

open Ieee754

private def halfGap : Binary64 := ⟨0x3ca0000000000000#_⟩ -- 2^-53
private def nextOne : Binary64 := ⟨0x3ff0000000000001#_⟩
private def nextEven : Binary64 := ⟨0x3ff0000000000002#_⟩
private def squareTail : Binary64 := ⟨0x3970000000000000#_⟩ -- 2^-104
private def minSub : Binary64 := ⟨1#_⟩
private def largest : Binary64 := ⟨0x7fefffffffffffff#_⟩
private def inf : Binary64 := ⟨0x7ff0000000000000#_⟩
private def nan : Binary64 := ⟨0x7ff0000000000001#_⟩

-- Midpoints round in opposite directions. The right input need not be smaller.
example : ops.twoSum 1 halfGap = some ⟨1, halfGap⟩ := by decide +kernel
example : ops.twoSum halfGap nextOne = some ⟨nextEven, -halfGap⟩ := by decide +kernel
example : ops.twoSum largest minSub = some ⟨largest, minSub⟩ := by decide +kernel
example : ops.twoSum largest largest = none := by decide +kernel

-- The head is finite, but the virtual addend overflows.
private def offset : Binary64 := ⟨0xfca8000000000000#_⟩ -- -3 * 2^970
example : Finite (offset + largest) ∧ ops.twoSum offset largest = none := by decide +kernel

-- Occupied bits exclude trailing zeros and the missing implicit bit in subnormals.
example : bands.low (-nextEven) = -51 ∧ bands.high (-nextEven) = 1 := by decide +kernel
example : bands.low minSub = -1074 ∧ bands.high minSub = -1073 := by decide +kernel
example : Normal ops bands [halfGap, 1] ∧ ¬Normal ops bands [1, nextOne] := by decide +kernel

-- The lower endpoint gives a least-subnormal tail. One binade lower would lose it.
private def tiny : Binary64 := ⟨0x0350000000000001#_⟩
example : (ops.twoProduct tiny nextOne).map Pair.lo = some minSub := by decide +kernel
example : ops.twoProduct ⟨0x0340000000000001#_⟩ nextOne = none := by decide +kernel

-- The upper sum endpoint and the splitter endpoint can hold simultaneously.
private def large : Binary64 := ⟨0x7e10000000000001#_⟩
example : (ops.twoProduct large ⟨0x41a0000000000001#_⟩).map Pair.lo =
    some (DoubleDouble.rn (2 ^ 917)) := by decide +kernel
example : ops.twoProduct large ⟨0x41b0000000000000#_⟩ = none := by decide +kernel
example : ops.twoProduct ⟨0x7e20000000000000#_⟩ 1 = none := by decide +kernel
example : ops.twoProduct minSub 1 = none := by decide +kernel
example : ops.twoProduct (-0) largest = some ⟨0, 0⟩ := by decide +kernel
example : ops.twoProduct minSub 0 = some ⟨0, 0⟩ := by decide +kernel
example : ops.twoProduct 0 inf = none ∧ ops.twoSum nan 1 = none := by decide +kernel
example : normalize? [nan] = none := by decide +kernel

-- List algorithms preserve a nonzero determinant-sized residual after cancellation.
example : product? ops [nextOne] [nextOne] = some [squareTail, nextEven] := by decide +kernel
example : sum? ops [squareTail, nextEven] [-nextEven] = some [squareTail] := by decide +kernel
example : normalize? [1, -0, -1] = some [] := by decide +kernel
example : compress? ops [halfGap, 1, -1] = some [halfGap] := by decide +kernel
example : estimate? ops [halfGap, 1] = some (1, 1 / 2 ^ 53) := by decide +kernel

example : sign [] = .eq ∧ sign [halfGap, -1] = .lt ∧ sign [-halfGap, 1] = .gt :=
  by decide +kernel

-- The fused guard accepts aligned subnormals and needs no splitter headroom.
example : fusedOps.twoProduct minSub 1 = some ⟨minSub, 0⟩ := by decide +kernel
example : fusedOps.twoProduct largest 1 = some ⟨largest, 0⟩ := by decide +kernel
example : fusedOps.twoProduct minSub 0.5 = none := by decide +kernel
example : fusedOps.twoProduct ⟨0x0340000000000001#_⟩ nextOne = none := by decide +kernel
example : fusedOps.twoProduct largest 2 = none ∧ fusedOps.twoProduct 0 nan = none := by decide +kernel
example : fusedOps.twoProduct (-0) 1 = some ⟨-0, 0⟩ := by decide +kernel
example : product? fusedOps [nextOne] [nextOne] = some [squareTail, nextEven] := by decide +kernel

-- Use the public laws without checking any bit or value relation on the output.
example {xs ys zs : List Binary64} (h : product? ops xs ys = some zs) :
    0 < value ops xs * value ops ys ↔ 0 < ops.val (leading ops zs) := by
  obtain ⟨hn, he⟩ := product_list_spec h
  rw [← he]
  exact (leading_sign hn).2.1

end Silmaril.Numeric.Expansion.Integration.Packed
