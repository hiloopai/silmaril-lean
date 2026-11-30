module

public import Silmaril.Computability.Collatz.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Computability.Collatz

open Silmaril.Computability.Collatz

theorem haltsWithin_eq_true (fuel n : Nat) :
    haltsWithin fuel n = true ↔ ∃ k ≤ fuel, iterate k n = 1 := by
  induction fuel generalizing n with
  | zero => simp [haltsWithin, iterate]
  | succ fuel ih =>
    simp only [haltsWithin, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (hn | ⟨k, hk, h⟩)
      · exact ⟨0, Nat.zero_le _, hn⟩
      · exact ⟨k + 1, Nat.succ_le_succ hk, h⟩
    · rintro ⟨k, hk, h⟩
      cases k with
      | zero => exact Or.inl h
      | succ k => exact Or.inr ⟨k, Nat.le_of_succ_le_succ hk, h⟩

theorem orbitHalts_iff (n : Nat) : OrbitHalts n ↔ ∃ k, iterate k n = 1 := by
  constructor
  · rintro ⟨fuel, hfuel⟩
    obtain ⟨k, _, hk⟩ := (haltsWithin_eq_true fuel n).mp hfuel
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (haltsWithin_eq_true k n).mpr ⟨k, Nat.le_refl _, hk⟩⟩

theorem emitsAtLeast_iff (k : Nat) :
    EmitsAtLeast k ↔ ∀ n, 0 < n → n ≤ k → OrbitHalts n := by
  induction k with
  | zero =>
    exact ⟨fun _ n hn hle => by omega, fun _ => .zero⟩
  | succ k ih =>
    constructor
    · intro h n hn hle
      cases h with
      | next before hit =>
        rcases Nat.lt_or_eq_of_le hle with hlt | rfl
        · exact ih.mp before n hn (Nat.le_of_lt_succ hlt)
        · exact hit
    · intro h
      exact .next (ih.mpr fun n hn hle => h n hn (Nat.le.step hle))
        (h _ (Nat.succ_pos k) (Nat.le_refl _))

private theorem quiet_of_missing {bound : Nat} (h : ¬ EmitsAtLeast bound) :
    ∃ k, EmitsAtLeast k ∧ ¬ EmitsAtLeast (k + 1) := by
  classical
  induction bound with
  | zero => exact (h .zero).elim
  | succ k ih =>
    by_cases hprefix : EmitsAtLeast k
    · exact ⟨k, hprefix, h⟩
    · exact ih hprefix

theorem eventuallyQuiet_iff :
    (∃ k, EmitsAtLeast k ∧ ¬ EmitsAtLeast (k + 1)) ↔ ∃ n, IsCounterexample n := by
  constructor
  · rintro ⟨k, hprefix, hnext⟩
    refine ⟨k + 1, Nat.succ_pos k, fun t ht => ?_⟩
    exact hnext (.next hprefix ((orbitHalts_iff _).mpr ⟨t, ht⟩))
  · rintro ⟨n, hn, hnever⟩
    apply quiet_of_missing (bound := n)
    intro h
    obtain ⟨k, hk⟩ := (orbitHalts_iff n).mp ((emitsAtLeast_iff n).mp h n hn (Nat.le_refl n))
    exact hnever k hk

end Silmaril.Proofs.Computability.Collatz
