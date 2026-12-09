module

public import Silmaril.Languages.Starlark.Lists.BinaryRepeat.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.BinaryRepeat

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.BinaryRepeat (Copies copy)

theorem of_copies {state : State} {payload : Array UInt8} {count : Int} {out : Outcome Value}
    (h : Copies state payload count out) : copy payload count state = out := by
  have notOverflow (lo : -2147483648 ≤ count) (hi : count ≤ 2147483647) :
      (decide (count < -2147483648) || decide (count > 2147483647)) = false := by
    simp [lo, hi]
  cases h with
  | empty h =>
    unfold copy checkedRepeatCount
    rw [ite_eq_left h]
    rfl
  | overflow hn hh =>
    have yes : (decide (count < -2147483648) || decide (count > 2147483647)) = true := by
      cases hh <;> simp_all
    unfold copy checkedRepeatCount
    rw [ite_eq_right hn, ite_eq_left yes]
    rfl
  | limit hn lo hi cap =>
    unfold copy checkedRepeatCount
    rw [ite_eq_right hn, ite_eq_right (by simp [notOverflow lo hi])]
    unfold checkSequenceSize
    rw [ite_eq_right (Nat.not_le.mpr cap)]
    rfl
  | copied hn lo hi cap =>
    unfold copy checkedRepeatCount
    rw [ite_eq_right hn, ite_eq_right (by simp [notOverflow lo hi])]
    unfold checkSequenceSize
    rw [ite_eq_left cap]
    change EStateM.Result.ok (Value.bytes (if count.toNat = 0 then #[] else
      (repeatFields payload.toList count.toNat).toArray)) state = _
    by_cases zero : count.toNat = 0 <;> simp [zero, repeatFields]

theorem copies_iff (state : State) (payload : Array UInt8) (count : Int) (out : Outcome Value) :
    Copies state payload count out ↔ copy payload count state = out := by
  refine ⟨of_copies, fun eq => ?_⟩
  have determined : ∃ result, Copies state payload count result := by
    by_cases empty : payload.size = 0
    · exact ⟨_, .empty empty⟩
    by_cases low : count < -2147483648
    · exact ⟨_, .overflow empty (.inl low)⟩
    by_cases high : 2147483647 < count
    · exact ⟨_, .overflow empty (.inr high)⟩
    by_cases cap : payload.size * count.toNat ≤ sequenceSizeLimit
    · exact ⟨_, .copied empty (Int.le_of_not_gt low) (Int.le_of_not_gt high) cap⟩
    · exact ⟨_, .limit empty (Int.le_of_not_gt low) (Int.le_of_not_gt high) (Nat.lt_of_not_ge cap)⟩
  obtain ⟨result, derivation⟩ := determined
  rwa [← eq, of_copies derivation]

theorem size_of_copy {state : State} {payload result : Array UInt8} {count : Int} {final : State}
    (h : Copies state payload count (.ok (.bytes result) final)) :
    result.size = payload.size * count.toNat ∧ result.size ≤ sequenceSizeLimit := by
  cases h with
  | empty h => simp [h, sequenceSizeLimit]
  | copied _ _ _ cap => simpa [Nat.mul_comm count.toNat payload.size] using cap

end Silmaril.Proofs.Languages.Starlark.Lists.BinaryRepeat
