module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Spec

/-! # Splitting and resuming a sequence of step calls -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs

open Core

variable {S : Type} {call : S → S → Result → Prop}
variable {s t u : S} {r : Result} {k j n : Nat} {b fuel : Option Nat}

theorem stops_ne_zero (h : Stops r) : r ≠ status 0 := by
  cases h <;> intro eq <;> cases eq
  contradiction

theorem shape (h : Executes call b k s t r) : Stops r ∨ r = status 0 := by
  induction h with
  | pause => exact .inr rfl
  | stop _ hr => exact .inl hr
  | more _ _ ih => exact ih

theorem bounded (h : Executes call (some n) k s t r) : k ≤ n ∧ (r = status 0 → k = n) := by
  generalize eq : some n = b at h
  induction h generalizing n with
  | pause => cases eq; exact ⟨le_rfl, fun _ => rfl⟩
  | @stop b _ _ _ _ hr =>
    cases b <;> cases eq
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), fun hz => (stops_ne_zero hr hz).elim⟩
  | @more b _ _ _ _ _ _ _ ih =>
    cases b <;> cases eq
    obtain ⟨le, pause⟩ := ih rfl
    exact ⟨Nat.succ_le_succ le, fun hz => congrArg Nat.succ (pause hz)⟩

theorem stops (h : Executes call none k s t r) : Stops r := by
  generalize eq : none = b at h
  induction h with
  | pause => cases eq
  | stop _ hr => exact hr
  | @more b _ _ _ _ _ _ _ ih => cases b <;> cases eq; exact ih rfl

private theorem map_succ_add (n : Nat) (fuel : Option Nat) :
    fuel.map (n + 1 + ·) = (fuel.map (n + ·)).map Nat.succ := by
  cases fuel <;> simp [Nat.succ_add]

private theorem map_zero_add (fuel : Option Nat) : fuel.map (0 + ·) = fuel := by
  cases fuel <;> simp

/-- A run ending in a stop can be replayed with any unused fuel. -/
theorem replay (h : Executes call b k s t r) (hr : Stops r) (fuel : Option Nat) :
    Executes call (fuel.map (k + ·)) k s t r := by
  induction h with
  | pause => exact (stops_ne_zero hr rfl).elim
  | stop hc hs =>
    rw [map_succ_add 0, map_zero_add]
    exact .stop hc hs
  | more hc _ ih =>
    rw [map_succ_add]
    exact .more hc (ih hr)

theorem resume (h : Executes call (some n) k s t (status 0))
    (rest : Executes call fuel j t u r) :
    Executes call (fuel.map (n + ·)) (k + j) s u r := by
  rw [← (bounded h).2 rfl]
  generalize eq : status 0 = zero at h
  generalize some n = b at h
  induction h with
  | pause => rw [map_zero_add, Nat.zero_add]; exact rest
  | stop _ hr => exact (stops_ne_zero hr eq.symm).elim
  | more hc _ ih =>
    rw [map_succ_add, Nat.succ_add]
    exact .more hc (ih rest eq)

private theorem uncons (h : Executes call (fuel.map Nat.succ) k s u r) :
    (k = 1 ∧ call s u r ∧ Stops r) ∨
      ∃ t j, k = j + 1 ∧ call s t (status 0) ∧ Executes call fuel j t u r := by
  generalize eq : fuel.map Nat.succ = b at h
  cases h with
  | pause => cases fuel <;> cases eq
  | stop hc hr => exact .inl ⟨rfl, hc, hr⟩
  | more hc rest =>
    cases Option.map_injective Nat.succ_injective eq
    exact .inr ⟨_, _, rfl, hc, rest⟩

theorem split_iff (n : Nat) (fuel : Option Nat) :
    Executes call (fuel.map (n + ·)) k s u r ↔
      (Executes call (some n) k s u r ∧ Stops r) ∨
      ∃ t j, Executes call (some n) n s t (status 0) ∧
        Executes call fuel j t u r ∧ k = n + j := by
  constructor
  · intro h
    induction n generalizing k s with
    | zero =>
      rw [map_zero_add] at h
      exact .inr ⟨s, k, .pause, h, (Nat.zero_add k).symm⟩
    | succ n ih =>
      rw [map_succ_add] at h
      rcases uncons h with ⟨rfl, hc, hr⟩ | ⟨t, j, rfl, hc, rest⟩
      · exact .inl ⟨.stop (fuel := some n) hc hr, hr⟩
      rcases ih rest with ⟨first, hr⟩ | ⟨v, l, first, last, rfl⟩
      · exact .inl ⟨.more hc first, hr⟩
      · exact .inr ⟨v, l, .more hc first, last, (Nat.succ_add n l).symm⟩
  · rintro (⟨first, hr⟩ | ⟨t, j, first, last, rfl⟩)
    · cases fuel with
      | none => exact replay first hr none
      | some m =>
        have h := replay first hr (some (n - k + m))
        simpa only [Option.map_some, ← Nat.add_assoc, Nat.add_sub_of_le (bounded first).1] using h
    · exact resume first last

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
