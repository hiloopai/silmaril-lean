module

public import Silmaril.SSA.KrishnaswamiSysSeq.Run.SysSeq.Thms

/-!
# Marked state sequences

Silmaril's data interface to Neel Krishnaswami's refinement §4.15 (L0).
An edge can admit both an internal step and a marked move.
-/

@[expose] public section

namespace SSA.Sys

variable {St : Type*}

/-- A single sequence witnessing `S.Inf s`. Keep it to reason about several
positions of the same run. -/
structure MarkedSeq (S : Sys St) (s : St) where
  state : ℕ → St
  start : state 0 = s
  tr : ∀ i, S.tr (state i) (state (i + 1))
  cofinal : ∀ i, ∃ j, i ≤ j ∧ S.move (state j) true (state (j + 1))

namespace MarkedSeq

variable {S : Sys St} {s t : St}

/-- The endpoints at position `i` admit a marked move. -/
def marked (r : S.MarkedSeq s) (i : ℕ) : Prop :=
  S.move (r.state i) true (r.state (i + 1))

/-- Discard the first `k` transitions of the given sequence. -/
def drop (r : S.MarkedSeq s) (k : ℕ) : S.MarkedSeq (r.state k) where
  state i := r.state (k + i)
  start := rfl
  tr i := r.tr (k + i)
  cofinal i := by
    obtain ⟨j, hij, hm⟩ := r.cofinal (k + i)
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_add_right k i) hij)
    exact ⟨l, Nat.le_of_add_le_add_left hij, hm⟩

/-- Prepend one transition, keeping every edge of the tail. -/
def cons (r : S.MarkedSeq t) (h : S.tr s t) : S.MarkedSeq s where
  state
    | 0 => s
    | i + 1 => r.state i
  start := rfl
  tr
    | 0 => by change S.tr s (r.state 0); rwa [r.start]
    | i + 1 => r.tr i
  cofinal i := by
    obtain ⟨j, hij, hm⟩ := r.cofinal i
    exact ⟨j + 1, Nat.le.step hij, hm⟩

end MarkedSeq
end SSA.Sys
