module

public import Silmaril.Computability.BusyBeaver.Maximum.Defs
public import Mathlib.Data.Set.Finite.Range
import Silmaril.Proofs.Computability.BusyBeaver.Maximum
import Silmaril.Proofs.Computability.BusyBeaver.TwoState

public section

namespace Silmaril.Computability.BusyBeaver

variable {Q Γ : Type} [Inhabited Q] [Inhabited Γ]

@[simp] theorem mem_haltTimes (n : Nat) :
    n ∈ haltTimes (Q := Q) (Γ := Γ) ↔ ∃ m : Machine Q Γ, n ∈ m.haltTime := Iff.rfl

theorem Machine.haltTimeOrZero_of_mem {m : Machine Q Γ} {n : Nat} (h : n ∈ m.haltTime) :
    m.haltTimeOrZero = n := Proofs.haltTimeOrZero_of_mem h

theorem Machine.haltTimeOrZero_of_not_dom (m : Machine Q Γ) (h : ¬ m.haltTime.Dom) :
    m.haltTimeOrZero = 0 := by
  classical
  exact Part.getOrElse_of_not_dom _ h 0

theorem haltTimes_finite [Fintype Q] [Fintype Γ] [DecidableEq Q] [DecidableEq Γ] :
    (haltTimes (Q := Q) (Γ := Γ)).Finite := Proofs.haltTimes_finite

@[simp] theorem timeMaximum_zero_states (symbols : Nat) : timeMaximum 0 symbols = 0 := by
  cases symbols <;> rfl

@[simp] theorem timeMaximum_zero_symbols (states : Nat) : timeMaximum states 0 = 0 := by
  cases states <;> rfl

/-- A bound applies to the maximum exactly when it bounds every realized first halt. -/
theorem timeMaximum_le_iff (states symbols bound : Nat) :
    timeMaximum (states + 1) (symbols + 1) ≤ bound ↔
      ∀ m : Machine (Fin (states + 1)) (Fin (symbols + 1)), ∀ n ∈ m.haltTime, n ≤ bound :=
  Proofs.timeMaximum_le_iff states symbols bound

theorem le_timeMaximum_of_mem (states symbols : Nat) {n : Nat}
    (h : n ∈ haltTimes (Q := Fin (states + 1)) (Γ := Fin (symbols + 1))) :
    n ≤ timeMaximum (states + 1) (symbols + 1) := Proofs.le_timeMaximum_of_mem states symbols h

/-- In positive dimensions an actual halting machine attains the maximum. -/
theorem timeMaximum_attained (states symbols : Nat) :
    timeMaximum (states + 1) (symbols + 1) ∈ haltTimes (Q := Fin (states + 1)) (Γ := Fin (symbols + 1)) :=
  Proofs.timeMaximum_attained states symbols

@[simp] theorem bb_zero : BB 0 = 0 := rfl

/-- A one-state machine halts immediately or keeps moving in one direction on fresh blanks. -/
theorem oneState_haltTime_eq_one {m : Machine (Fin 1) Γ} {n : Nat} (h : n ∈ m.haltTime) :
    n = 1 := Proofs.oneState_haltTime_eq_one h

@[simp] theorem timeMaximum_one_state (symbols : Nat) : timeMaximum 1 (symbols + 1) = 1 :=
  Nat.le_antisymm ((timeMaximum_le_iff 0 symbols 1).2 fun _ _ h => le_of_eq (oneState_haltTime_eq_one h))
    (le_timeMaximum_of_mem 0 symbols Proofs.one_mem_haltTimes)

@[simp] theorem bb_one : BB 1 = 1 := timeMaximum_one_state 1

/-- The lower bound is witnessed independently of the exhaustive upper bound. -/
theorem twoState_six_steps : 6 ∈ haltTimes (Q := Fin 2) (Γ := Fin 2) := Proofs.twoState_six_steps

/-- The exhaustive check covers all four table entries and excludes nonhalting runs. -/
theorem twoState_upper (m : Machine (Fin 2) (Fin 2)) {n : Nat} (h : n ∈ m.haltTime) :
    n ≤ 6 := Proofs.twoState_upper m h

@[simp] theorem bb_two : BB 2 = 6 :=
  Nat.le_antisymm ((timeMaximum_le_iff 1 1 6).2 fun m _ h => twoState_upper m h)
    (le_timeMaximum_of_mem 1 1 twoState_six_steps)

end Silmaril.Computability.BusyBeaver
