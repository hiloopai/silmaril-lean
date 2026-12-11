module

import Silmaril.Numeric.Expansion.Linear.FastSum.Binary64.Thms

/-! Cancellation after a midpoint, with and without spare input bits. -/

namespace Silmaril.Numeric.Expansion.Linear.FastSum

open Integration.Packed (ops bands sign)
open Integration.Packed.Linear (fastCore?)

private abbrev Word := Ieee754.Binary64
private def half : Word := ⟨0x3fe0000000000000#_⟩
private def a : Word := ⟨0x4340000000000003#_⟩  -- 2^53 + 6
private def b : Word := ⟨0xc340000000000007#_⟩  -- -(2^53 + 14)
private def head : Word := ⟨0x4340000000000004#_⟩
private def negSix : Word := ⟨0xc018000000000000#_⟩
private def negSeven : Word := ⟨0xc01c000000000000#_⟩
private def negEight : Word := ⟨0xc020000000000000#_⟩
private def huge : Word := ⟨0x46d0000000000000#_⟩  -- 2^110

-- Trace of Binary64.counterexample. The final addition is exact.
example : fastCore? half half = some ⟨1, 0⟩ := by decide +kernel
example : ops.twoSum 1 a = some ⟨head, -1⟩ := by decide +kernel
example : ops.twoSum head b = some ⟨negSix, 0⟩ := by decide +kernel
example : ¬Width bands 52 [half, a] ∧ ¬Width bands 52 [half, b] := by decide +kernel
example : ¬Budget ops bands 52 0 [half, half, a, b] := by decide +kernel
example : Integration.Packed.Linear.fastSum? [half, a] [half, b] = none := by
  simp only [Integration.Packed.Linear.fastSum?, fastSum?, fastSumRaw?, merge,
    List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel
example : compressRaw? ops fastCore? [-1, negSix] = some [negSeven] := by decide +kernel
example : sign [-1, negSix] = .lt := by decide +kernel

-- The offending multi-bit word need not be the final carry.
example : valid ops bands .nonadjacent [half, b, huge] := by decide +kernel
example : fastSumRaw? ops fastCore? [half, a] [half, b, huge] =
    some [-1, negSix, huge] := by
  simp only [fastSumRaw?, merge, List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel
example : valid ops bands .strong [-1, negSix, huge] = false := by decide +kernel

-- Same total (-7), one fewer occupied bit in each large operand. No output test.
private def c : Word := ⟨0x4340000000000002#_⟩  -- 2^53 + 4
private def d : Word := ⟨0xc340000000000006#_⟩  -- -(2^53 + 12)

example : fastSumRaw? ops fastCore? [half, c] [half, d] = some [1, negEight] := by
  simp only [fastSumRaw?, merge, List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel

example {zs : List Word} (h : fastSumRaw? ops fastCore? [half, c] [half, d] = some zs) :
    Shape ops bands .strong zs :=
  nonadjacent_strong (Binary64.nonadjacent (valid_iff.mp (by decide +kernel))
    (valid_iff.mp (by decide +kernel)) (by decide +kernel) (by decide +kernel) h)

-- The prefix budget can also certify overlapping full-width and shorter words.
private def e : Word := ⟨0xc340000000000008#_⟩  -- -(2^53 + 16)

example {zs : List Word} (h : fastSumRaw? ops fastCore? [half, a] [half, e] = some zs) :
    Shape ops bands .nonadjacent zs := by
  refine Binary64.nonadjacent_of_budget ?_ h
  simp only [merge, List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel

example : fastSumRaw? ops fastCore? [half, a] [half, e] = some [-1, negEight] := by
  simp only [fastSumRaw?, merge, List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel

-- The range guard still matters even on inputs with only one occupied bit.
private def top : Word := ⟨0x7fe0000000000000#_⟩
private def sub : Word := ⟨1#_⟩

example : Width bands 1 [sub, top] := by decide +kernel
example : fastSumRaw? ops fastCore? [top] [top] = none := by
  simp only [fastSumRaw?, merge, List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel
example : fastSumRaw? ops fastCore? [sub] [-sub] = some [] := by
  simp only [fastSumRaw?, merge, List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel

end Silmaril.Numeric.Expansion.Linear.FastSum
