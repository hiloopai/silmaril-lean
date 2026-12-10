module

import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Thms

/-! Source schedules on binary64, including a strong but adjacent fast sum. -/

namespace Silmaril.Numeric.Expansion.Integration.Packed.Linear

open Ieee754
open Expansion.Linear (valid Shape)

private def minSub : Binary64 := ⟨1#_⟩
private def largest : Binary64 := ⟨0x7fefffffffffffff#_⟩
private def inf : Binary64 := ⟨0x7ff0000000000000#_⟩
private def halfGap : Binary64 := ⟨0x3ca0000000000000#_⟩
private def nextOne : Binary64 := ⟨0x3ff0000000000001#_⟩

-- At either midpoint the chosen head has an even coefficient.
example : fast? 1 halfGap = some ⟨1, halfGap⟩ := by decide +kernel
example : fast? nextOne halfGap = some ⟨⟨0x3ff0000000000002#_⟩, -halfGap⟩ := by decide +kernel
example : fast? halfGap 1 = none := by decide +kernel
example : fast? (-1) 1 = some ⟨0, 0⟩ := by decide +kernel
example : fast? largest minSub = some ⟨largest, minSub⟩ := by decide +kernel
example : fast? largest largest = none ∧ fast? inf 0 = none := by decide +kernel

-- Shewchuk Figure 10 at precision 53. Two successive upward midpoint rounds
-- leave -1 and -2. Thus nonadjacency of the inputs does not suffice.
private def pred : Binary64 := ⟨0x434fffffffffffff#_⟩ -- 2^54 - 2
private def top : Binary64 := ⟨0x4370000000000000#_⟩ -- 2^56
private def head : Binary64 := ⟨0x4378000000000000#_⟩ -- 3 * 2^55
private def left : List Binary64 := [0.5, pred]
private def right : List Binary64 := [0.5, pred, top]
private def adjacent : List Binary64 := [-1, -2, head]

example : valid ops bands .nonadjacent left && valid ops bands .nonadjacent right := by decide +kernel
example : fastSum? left right = some adjacent := by
  simp only [fastSum?, Expansion.Linear.fastSum?, Expansion.Linear.fastSumRaw?, left, right,
    Expansion.Linear.merge, List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel
example : valid ops bands .strong adjacent ∧ valid ops bands .nonadjacent adjacent = false :=
  by decide +kernel

private theorem compressed : compress? adjacent = some [-3, head] := by decide +kernel
example : Shape ops bands .nonadjacent [-3, head] := (compress_spec compressed).2.2

-- Input validation, exact cancellation and an overflow despite normal input.
example : fastSum? [1] [-1] = some [] := by
  simp only [fastSum?, Expansion.Linear.fastSum?, Expansion.Linear.fastSumRaw?,
    Expansion.Linear.merge, List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel
example : fastSum? [1, 2, 4] [] = none := by decide +kernel
example : compress? [1, 2, 4] = some [7] := by decide +kernel
example : compress? [] = some [] ∧ compress? [minSub, 1] = some [minSub, 1] := by decide +kernel
example : compress? [1, 1] = none ∧ compress? [-0] = none ∧ compress? [inf] = none :=
  by decide +kernel
private def overflowHalf : Binary64 := ⟨0x7c90000000000000#_⟩ -- 2^970
example : valid ops bands .normal [overflowHalf, largest] ∧
    compress? [overflowHalf, largest] = none := by decide +kernel

-- The two product streams overlap. Both carry updates emit nonzero residuals.
private def small : Binary64 := ⟨0x3c90000000000001#_⟩ -- nextOne * 2^-54
private def factor : Binary64 := ⟨0x3ff4000000000002#_⟩ -- 5/4 + 2^-51
private def scaled : List Binary64 :=
  [⟨0x3930000000000008#_⟩, ⟨0xb950000000000000#_⟩, ⟨0xbc9bfffffffffff4#_⟩, ⟨0x3ff4000000000004#_⟩]

example : scale? .nonadjacent [small, nextOne] factor = some scaled := by decide +kernel
example : scaleFused? .nonadjacent [small, nextOne] factor = some scaled := by decide +kernel
example : scale? .normal [1, 2, 4] (-0) = some [] := by decide +kernel
example : scale? .normal [] inf = none ∧ scaleFused? .normal [] inf = none := by decide +kernel
example : scale? .normal [minSub] 1 = none := by decide +kernel
example : scaleFused? .nonadjacent [minSub] 1 = some [minSub] := by decide +kernel
example : scaleFused? .normal [minSub] 0.5 = none := by decide +kernel

-- The sufficient spacing criterion is conservative. The four-word result
-- above succeeds outside it. This sparser multiword case needs no output scan.
example : ¬ ScaleSpaced [small, nextOne] factor := by decide +kernel
private def sparse : List Binary64 := [⟨0x3930000000000000#_⟩, nextOne] -- 2^-108, 1 + 2^-52

example : (Expansion.Linear.scaleRaw? ops fastCore? sparse nextOne).isSome := by decide +kernel
example {zs : List Binary64} (h : Expansion.Linear.scaleRaw? ops fastCore? sparse nextOne = some zs) :
    Shape ops bands .nonadjacent zs :=
  scaleRaw_spaced (by decide +kernel) h

-- No input or output shape check is needed for the raw singleton scale.
example {x a : Binary64} {zs : List Binary64}
    (h : Expansion.Linear.scaleRaw? ops fastCore? [x] a = some zs) :
    Shape ops bands .nonadjacent zs := scaleRaw_singleton h

end Silmaril.Numeric.Expansion.Integration.Packed.Linear
