module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Labels.Defs

@[expose] public section

/-! # The production loop label search finds the first unused candidate -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Labels

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.Labels

private theorem suffix_ne (n : Nat) : "loop" ++ n.repr ≠ "loop" := by
  intro h
  exact Nat.repr_ne_empty ((String.append_right_inj "loop").mp (h.trans String.append_empty.symm))

private theorem injective {a b : Nat} (h : candidate a = candidate b) : a = b := by
  unfold candidate at h
  split at h <;> split at h
  · simp_all
  · exact absurd h.symm (suffix_ne _)
  · exact absurd h (suffix_ne _)
  · have eq := congrArg String.toList ((String.append_right_inj "loop").mp h)
    change a.repr.toList = b.repr.toList at eq
    rw [Nat.toList_repr, Nat.toList_repr] at eq
    rw [← Nat.ofDigitChars_ten_toDigits (n := a), ← Nat.ofDigitChars_ten_toDigits (n := b), eq]

/-- Each failed attempt spends one element of `remaining`. Injectivity ensures that
erasing that occurrence cannot lose a future candidate, even with duplicate labels. -/
private theorem search (used : List String) (n k : Nat) (remaining : List String)
    (short : remaining.length < n)
    (covers : ∀ j, k ≤ j → candidate j ∈ used → candidate j ∈ remaining) :
    ∃ j, k ≤ j ∧ j < k + n ∧ freshLoopLabel.pick used n k = candidate j ∧
      candidate j ∉ used ∧ ∀ i, k ≤ i → i < j → candidate i ∈ used := by
  induction n generalizing k remaining with
  | zero => omega
  | succ n ih =>
    rw [freshLoopLabel.pick.eq_2]
    change ∃ j, _ ∧ _ ∧ (if used.contains (candidate k) then
      freshLoopLabel.pick used n (k + 1) else candidate k) = candidate j ∧ _
    simp only [List.contains_iff_mem]
    split
    next hit =>
      have mem := covers k (Nat.le_refl _) hit
      have len := List.length_pos_of_mem mem
      have smaller : (remaining.erase (candidate k)).length < n := by
        rw [List.length_erase_of_mem mem]
        omega
      have keep : ∀ j, k + 1 ≤ j → candidate j ∈ used → candidate j ∈ remaining.erase (candidate k) := by
        intro j hj h
        rw [List.mem_erase_of_ne (show candidate j ≠ candidate k from fun e => by
          have := injective e
          omega)]
        exact covers j (by omega) h
      obtain ⟨j, lo, hi, pick, free, prev⟩ := ih (k + 1) _ smaller keep
      refine ⟨j, by omega, by omega, pick, free, ?_⟩
      intro i ge lt
      by_cases e : i = k
      · exact e.symm ▸ hit
      · exact prev i (by omega) lt
    next miss => exact ⟨k, by omega, by omega, rfl, miss, by intros; omega⟩

theorem fresh (T : Typing) (s : LState) (avoid : List String) :
    ∃ k, 1 ≤ k ∧ k ≤ (s.labels ++ avoid).length + 1 ∧
      ((freshLoopLabel avoid).run T).run s = .ok (candidate k, s) ∧
      candidate k ∉ s.labels ++ avoid ∧
      ∀ j, 1 ≤ j → j < k → candidate j ∈ s.labels ++ avoid := by
  let used := s.labels ++ avoid
  obtain ⟨k, lo, hi, eq, free, prev⟩ :=
    search used (used.length + 1) 1 used (by omega) (fun _ _ h => h)
  refine ⟨k, lo, by unfold used at hi; omega, ?_, free, prev⟩
  rw [← eq]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Labels
