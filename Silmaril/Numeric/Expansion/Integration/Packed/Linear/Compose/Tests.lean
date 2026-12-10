module

import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Compose.Thms

/-! Chain the fast-sum and scale counterexamples without testing intermediate shapes. -/

namespace Silmaril.Numeric.Expansion.Integration.Packed.Linear.Compose

open Ieee754
open Expansion.Linear.Scale (split_backend fused_backend)

private def left : List Binary64 := [0.5, ⟨0x4340000000000003#_⟩] -- 2^53 + 6
private def right : List Binary64 := [0.5, ⟨0xc340000000000007#_⟩] -- -(2^53 + 14)
private def touching : List Binary64 := [0.359375, 1, -2]
private def factor : Binary64 := 9007199254740987 -- 2^53 - 5

-- The raw fast sum [-1, -6] fails the strong filter. Repair it directly.
private theorem repaired : sum? left right = some [-7] := by
  simp only [sum?, Expansion.Linear.fastSumRaw?, left, right, Expansion.Linear.merge,
    List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel

-- The mixed-sign scale witness is strong but has touching words. Compress
-- before scaling so the result is reusable without a strong output filter.
example : input? touching = none := by decide +kernel
private theorem ready : Packed.Linear.compress? touching = some [-0.640625] := by decide +kernel
private def row : List Binary64 := [0.203125, -5770237022568445]
private theorem scaled : scale? ops [-0.640625] factor = some row := by decide +kernel

-- Multiply the two results using the other product backend. Both right-hand
-- words contribute. A final cancellation exposes the positive low word.
private def high : Binary64 := 40391659157979112
private def result : List Binary64 := [1.578125, high]

private theorem multiplied : product? fusedOps [-7] row = some result := by
  have h₁ : scale? fusedOps [-7] 0.203125 = some [-1.421875] := by decide +kernel
  have h₂ : scale? fusedOps [-7] (-5770237022568445) = some [3, high] := by decide +kernel
  simp [product?, row, h₁, h₂]
  simp only [sum?, Expansion.Linear.fastSumRaw?, Expansion.Linear.merge,
    List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel

private theorem canceled : sum? result [-high] = some [1.578125] := by
  simp only [sum?, Expansion.Linear.fastSumRaw?, result, Expansion.Linear.merge,
    List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel

private def chain? : Option (List Binary64) := do
  let s ← sum? (← input? left) (← input? right)
  let t ← scale? ops (← Packed.Linear.compress? touching) factor
  sum? (← product? fusedOps s t) [-high]

example : chain? = some [1.578125] := by
  have hl : input? left = some left := by decide +kernel
  have hr : input? right = some right := by decide +kernel
  simp [chain?, hl, hr, repaired, ready, scaled, multiplied, canceled]

-- The only shape proofs by computation are for the external operands.
example : Nonadjacent row ∧ Nonadjacent [1.578125] := by
  have hl : Nonadjacent left := Expansion.Linear.valid_iff.mp (by decide +kernel)
  have hr : Nonadjacent right := Expansion.Linear.valid_iff.mp (by decide +kernel)
  have hs := (sum_spec hl hr repaired).2.2
  have ht := (scale_spec split_backend (Packed.Linear.compress_spec ready).2.2 scaled).2.2
  have hp := (product_spec fused_backend hs multiplied).2.2
  exact ⟨ht, (sum_spec hp (Expansion.Linear.valid_iff.mp (by decide +kernel)) canceled).2.2⟩

-- Two multiword factors, with one positive and one negative row.
example : product? ops [1, 4] [1, -8] = some [-35] := by
  have h₁ : scale? ops [1, 4] 1 = some [5] := by decide +kernel
  have h₂ : scale? ops [1, 4] (-8) = some [-40] := by decide +kernel
  simp [product?, h₁, h₂]
  simp only [sum?, Expansion.Linear.fastSumRaw?, Expansion.Linear.merge,
    List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel

example {xs ys zs : List Binary64} (hx : Nonadjacent xs) (h : product? ops xs ys = some zs) :
    sign zs =
      let t := value ops xs * value ops ys
      if t < 0 then .lt else if 0 < t then .gt else .eq := by
  obtain ⟨hv, _, hn⟩ := product_spec split_backend hx h
  exact sign_eq hn hv

-- Range guards and the difference between failure and exact zero.
private def inf : Binary64 := ⟨0x7ff0000000000000#_⟩
private def minSub : Binary64 := ⟨1#_⟩

example : input? [inf] = none ∧ input? [-0] = none ∧ input? [1, 1] = none := by decide +kernel
example : product? ops [minSub] [1] = none := by decide +kernel
example : product? fusedOps [minSub] [1] = some [minSub] := by decide +kernel
example : product? fusedOps [minSub] [0.5] = none := by decide +kernel
example : product? ops [] [inf] = none ∧ product? ops [1] [] = some [] := by decide +kernel
example : scale? ops left (-0) = some [] := by decide +kernel

end Silmaril.Numeric.Expansion.Integration.Packed.Linear.Compose
