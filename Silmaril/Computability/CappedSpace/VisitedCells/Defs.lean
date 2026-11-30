module

public import Silmaril.Computability.CappedSpace.TapeWindow.Defs
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace Silmaril.Computability.CappedSpace.VisitedCells

variable {Q Γ : Type} [Inhabited Γ]

/-- A native trace with its exact transition count and set of visited head
coordinates. The zero-step trace already visits its sole configuration's
head. Inserting into the set counts repeated visits once. -/
inductive Trace (m : BusyBeaver.Machine Q Γ) : Nat → BusyBeaver.Config Q Γ →
    BusyBeaver.Config Q Γ → Finset Int → Prop where
  | nil (source : BusyBeaver.Config Q Γ) : Trace m 0 source source {source.head}
  | cons {n source next final visited} (step : m.step source = some next)
      (tail : Trace m n next final visited) : Trace m (n + 1) source final (insert source.head visited)

/-- A blank-start accepting halt that visits at most `s` distinct cells. -/
def AcceptsWithin (m : BusyBeaver.Machine Q Γ) (accept : Q → Bool) [Inhabited Q] (s : Nat) : Prop :=
  ∃ n final visited, Trace m n BusyBeaver.Machine.initial final visited ∧ visited.card ≤ s ∧
    m.step final = none ∧ accept final.state = true

/-- For `left < s`, the width-`s` window `[-left, s - 1 - left]`. -/
def window (s left : Nat) : TapeWindow.Window := ⟨left, s - 1 - left⟩

/-- Try each width-`s` window that contains the blank-start head at zero.
When `s = 0` there are no candidates, so the answer is `false`. -/
def decide (m : BusyBeaver.Machine Q Γ) (accept : Q → Bool) [Inhabited Q] [Fintype Q] [Fintype Γ]
    (s : Nat) : Bool :=
  (List.range s).any fun left => TapeWindow.decide (window s left) m accept

/-- Number of configurations used by each candidate's fuel bound. -/
def configurationCount (s : Nat) (Q Γ : Type) [Fintype Q] [Fintype Γ] : Nat :=
  Fintype.card Q * s * Fintype.card Γ ^ s

end Silmaril.Computability.CappedSpace.VisitedCells
