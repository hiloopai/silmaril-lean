module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Counting attempts in Neel Krishnaswami's counter loop, *ssa-v2*
§7.3 at 23870e57. These are Silmaril definitions for the scheduler proofs. -/

@[expose] public section
namespace SSA.CASMany

/-- Before success, `value i` is the worker's expectation. After
success it is the returned number. -/
structure Tally (I : Type) where
  pending : Finset I
  writes : ℕ
  value : I → ℕ

variable {I : Type} [DecidableEq I]

def initial (s : Finset I) : Tally I := ⟨s, 0, fun _ => 0⟩

def Tally.win (b : Tally I) (i : I) : Tally I :=
  ⟨b.pending.erase i, b.writes + 1, b.value⟩

def Tally.miss (b : Tally I) (i : I) (j : ℕ) : Tally I :=
  ⟨b.pending, b.writes, Function.update b.value i j⟩

/-- The invariant records the linearization order *at every prefix*.
Exactly one completed thread owns each old value below the write count. -/
structure Valid (s : Finset I) (b : Tally I) : Prop where
  sub : b.pending ⊆ s
  expect : ∀ i ∈ b.pending, b.value i ≤ b.writes
  count : b.pending.card + b.writes = s.card
  old : ∀ i ∈ s, i ∉ b.pending → b.value i < b.writes
  once : ∀ k < b.writes, ∃! i, i ∈ s ∧ i ∉ b.pending ∧ b.value i = k

/-- A mismatch may skip forward under RA. Under strong SC it must
report the current count. The actor is part of the transition. -/
inductive Turn (sc : Bool) (b : Tally I) (i : I) : Tally I → Prop
  | win : i ∈ b.pending → b.value i = b.writes → Turn sc b i (b.win i)
  | miss (j : ℕ) : i ∈ b.pending → b.value i < j → j ≤ b.writes →
      (sc = true → j = b.writes) → Turn sc b i (b.miss i j)

/-- Counted comparison schedules. -/
inductive Run (sc : Bool) : Tally I → ℕ → Tally I → Prop
  | nil (b) : Run sc b 0 b
  | step {i b c d k} : Turn sc b i c → Run sc c k d → Run sc b (k + 1) d

/-- Maximum number of comparisons by workers all current at the start. -/
def triangular : ℕ → ℕ
  | 0 => 0
  | k + 1 => triangular k + k + 1

/-- Charge each pending worker once per write it has yet to observe. -/
def Tally.budget (b : Tally I) : ℕ :=
  triangular b.pending.card + ∑ i ∈ b.pending, (b.writes - b.value i)

end SSA.CASMany
