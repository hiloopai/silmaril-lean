module

public import Silmaril.Computability.BusyBeaver.Defs
import Silmaril.Proofs.Computability.BusyBeaver.FirstHalt

public section

namespace Silmaril.Computability.BusyBeaver.Machine

variable {Q Γ : Type} [Inhabited Γ] (m : Machine Q Γ)

@[simp] theorem runFrom_zero (c : Config Q Γ) : m.runFrom 0 c = some c := rfl

theorem runFrom_succ (n : Nat) (c : Config Q Γ) :
    m.runFrom (n + 1) c = (m.step c).bind (m.runFrom n) :=
  Proofs.runFrom_succ m n c

theorem runFrom_add (i j : Nat) (c : Config Q Γ) :
    m.runFrom (i + j) c = (m.runFrom i c).bind (m.runFrom j) :=
  Proofs.runFrom_add m i j c

theorem runFrom_succ_last (n : Nat) (c : Config Q Γ) :
    m.runFrom (n + 1) c = (m.runFrom n c).bind m.step :=
  Proofs.runFrom_succ_last m n c

theorem runFrom_none_of_le {i j : Nat} {c : Config Q Γ}
    (hle : i ≤ j) (h : m.runFrom i c = none) : m.runFrom j c = none :=
  Proofs.runFrom_none_of_le m hle h

theorem firstHaltFrom_iff_first_none (c : Config Q Γ) (n : Nat) :
    m.FirstHaltFrom c n ↔ m.runFrom n c = none ∧ ∀ k < n, m.runFrom k c ≠ none :=
  Proofs.firstHaltFrom_iff_first_none m c n

@[simp] theorem mem_haltTimeFrom_iff (c : Config Q Γ) (n : Nat) :
    n ∈ m.haltTimeFrom c ↔ m.FirstHaltFrom c n :=
  Proofs.mem_haltTimeFrom_iff m c n

theorem firstHaltFrom_unique {c : Config Q Γ} {i j : Nat}
    (hi : m.FirstHaltFrom c i) (hj : m.FirstHaltFrom c j) : i = j :=
  Part.mem_unique ((m.mem_haltTimeFrom_iff c i).2 hi) ((m.mem_haltTimeFrom_iff c j).2 hj)

theorem haltTimeFrom_dom_iff (c : Config Q Γ) :
    (m.haltTimeFrom c).Dom ↔ ∃ n, m.FirstHaltFrom c n := by
  simp [Part.dom_iff_mem]

theorem runFor_eq_halted_iff (fuel remaining : Nat) (c last : Config Q Γ) :
    m.runFor fuel c = .halted remaining last ↔
      ∃ n, n + remaining + 1 = fuel ∧ m.runFrom n c = some last ∧ m.step last = none :=
  Proofs.runFor_eq_halted_iff m fuel remaining c last

theorem haltWithinFrom_eq_some_iff (fuel n : Nat) (c : Config Q Γ) :
    m.haltWithinFrom fuel c = some n ↔ m.FirstHaltFrom c n ∧ n ≤ fuel :=
  Proofs.haltWithinFrom_eq_some_iff m fuel n c

theorem haltWithinFrom_realizes (fuel n : Nat) (c : Config Q Γ) :
    m.haltWithinFrom fuel c = some n ↔ n ∈ m.haltTimeFrom c ∧ n ≤ fuel := by
  rw [m.haltWithinFrom_eq_some_iff, m.mem_haltTimeFrom_iff]

/-- A bounded run returns no count exactly when there is no halt within that bound. -/
theorem haltWithinFrom_eq_none_iff (fuel : Nat) (c : Config Q Γ) :
    m.haltWithinFrom fuel c = none ↔ ¬ ∃ n, n ∈ m.haltTimeFrom c ∧ n ≤ fuel := by
  rw [Option.eq_none_iff_forall_ne_some, not_exists]
  exact forall_congr' fun n => not_congr (m.haltWithinFrom_realizes fuel n c)

variable [Inhabited Q]

@[simp] theorem mem_haltTime_iff (n : Nat) : n ∈ m.haltTime ↔ m.FirstHalt n :=
  m.mem_haltTimeFrom_iff initial n

theorem haltTime_dom_iff : m.haltTime.Dom ↔ ∃ n, m.FirstHalt n :=
  m.haltTimeFrom_dom_iff initial

theorem haltWithin_realizes (fuel n : Nat) :
    m.haltWithin fuel = some n ↔ n ∈ m.haltTime ∧ n ≤ fuel :=
  m.haltWithinFrom_realizes fuel n initial

end Silmaril.Computability.BusyBeaver.Machine
