module

import Silmaril.SSA.KrishnaswamiSysSeq.Thms

/-!
# Clients of Neel Krishnaswami's infinite marked runs

The counter advances at each position. Exactly at positive squares, the
same endpoints also admit a marked move. An instrumented counter records
the choice of transition in a bit.
-/

open SSA

namespace SysSeqClient

def counter : Sys ℕ where
  step i j := j = i + 1
  move i b j := b = true ∧ j = i + 1 ∧ ∃ k, i = (k + 1) * (k + 1)
  bot _ := False

def squares : counter.MarkedSeq 0 where
  state i := i
  start := rfl
  tr _ := Or.inl rfl
  cofinal i := by
    refine ⟨(i + 1) * (i + 1), ?_, rfl, rfl, i, rfl⟩
    rw [Nat.mul_succ]
    omega

theorem state_eq_index (r : counter.MarkedSeq 0) (i : ℕ) : r.state i = i := by
  induction i with
  | zero => exact r.start
  | succ i ih =>
    have h : r.state (i + 1) = r.state i + 1 := by
      rcases r.tr i with h | ⟨_, _, h, _⟩ <;> exact h
    rw [h, ih]

theorem near_iff_square (n : ℕ) : counter.Near n 0 ↔ ∃ k, n = (k + 1) * (k + 1) := by
  rw [Sys.near_iff_markedSeq]
  constructor
  · rintro ⟨r, _, _, k, hk⟩
    exact ⟨k, (state_eq_index r n).symm.trans hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨squares, rfl, rfl, k, hk⟩

-- No choice of a witnessing sequence can bound the gaps between marks.
theorem unbounded_gaps (r : counter.MarkedSeq 0) (n : ℕ) :
    ∃ i, ∀ j, i ≤ j → j ≤ i + n → ¬ r.marked j := by
  refine ⟨(n + 1) * (n + 1) + 1, ?_⟩
  rintro j hlow hhigh ⟨_, _, k, hk⟩
  rw [state_eq_index] at hk
  by_cases h : k ≤ n
  · have hk' : k + 1 ≤ n + 1 := Nat.succ_le_succ h
    have := Nat.mul_le_mul hk' hk'
    omega
  · have h' : (n + 1) + 1 ≤ k + 1 := by omega
    have bound := Nat.mul_le_mul h' h'
    rw [Nat.mul_succ, Nat.succ_mul] at bound
    omega

example : counter.Inf 0 := (Sys.inf_iff_seq).2 ⟨_, rfl, squares.tr, squares.cofinal⟩

example : counter.Near 1 0 ∧ counter.Near 4 0 :=
  ⟨(near_iff_square 1).2 ⟨0, rfl⟩, (near_iff_square 4).2 ⟨1, rfl⟩⟩

example : counter.Near 2 7 :=
  squares.near (i := 7) (k := 2) ⟨rfl, rfl, 2, rfl⟩

def logged : Sys (ℕ × Bool) where
  step u v := counter.step u.1 v.1 ∧ v.2 = false
  move u b v := counter.move u.1 b v.1 ∧ v.2 = true
  bot _ := False

theorem logSim : counter.Sim logged (fun i u => i = u.1) where
  step _ _ j h ht := ⟨(j, false), ⟨h ▸ ht, rfl⟩, rfl⟩
  move _ _ b j h hm := ⟨b, (j, true), ⟨h ▸ hm, rfl⟩, id, rfl⟩
  bot _ _ _ h := h

-- One target sequence records every square, despite the competing internal steps.
theorem recorded :
    ∃ q : logged.MarkedSeq (0, false), (∀ i, (q.state i).1 = i) ∧
      ∀ k, (q.state ((k + 1) * (k + 1) + 1)).2 = true := by
  obtain ⟨q, hr, hm⟩ := logSim.lift_markedSeq (v := (0, false)) rfl squares
  exact ⟨q, fun i => (hr i).symm, fun k => (hm _ ⟨rfl, rfl, k, rfl⟩).2⟩

example : logged.Near 4 (0, false) := logSim.near rfl ((near_iff_square 4).2 ⟨1, rfl⟩)

-- A run of steps alone need not have even one marked edge.
def silent : Sys ℕ := { counter with move := fun _ _ _ => False }

example : silent.Div 0 ∧ ¬ silent.Inf 0 := by
  refine ⟨⟨fun _ => True, trivial, fun i _ => Or.inr ⟨i + 1, rfl, trivial⟩⟩, ?_⟩
  intro hi
  obtain ⟨_, _, _, hm⟩ := hi.exists_seq
  obtain ⟨_, _, h⟩ := hm 0
  exact h

end SysSeqClient
