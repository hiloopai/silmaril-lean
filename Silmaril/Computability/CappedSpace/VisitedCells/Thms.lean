module

public import Silmaril.Computability.CappedSpace.VisitedCells.Defs
public import Silmaril.Computability.CappedSpace.TapeWindow.Thms
import Silmaril.Proofs.Computability.CappedSpace.VisitedCells

public section

namespace Silmaril.Computability.CappedSpace.VisitedCells

variable {s : Nat}

theorem width_window {left : Nat} (inRange : left < s) : (window s left).width = s :=
  Proofs.Computability.CappedSpace.VisitedCells.width_window inRange

/-- Sum of the configured transition fuel over all candidates. The decider can
stop earlier when a candidate accepts. -/
theorem fuel_sum (s : Nat) (Q Γ : Type) [Fintype Q] [Fintype Γ] :
    ((List.range s).map fun left => TapeWindow.count (window s left) Q Γ - 1).sum =
      s * (configurationCount s Q Γ - 1) :=
  Proofs.Computability.CappedSpace.VisitedCells.fuel_sum s Q Γ

variable {Q Γ : Type} [Inhabited Γ] {m : BusyBeaver.Machine Q Γ}
  {n : Nat} {source final : BusyBeaver.Config Q Γ} {visited : Finset Int}

/-- Unit head moves make the set of visited coordinates a closed integer
interval containing the initial head. -/
theorem Trace.interval (trace : Trace m n source final visited) :
    ∃ low high, low ≤ source.head ∧ source.head ≤ high ∧ visited = Finset.Icc low high :=
  Proofs.Computability.CappedSpace.VisitedCells.interval trace

/-- For a run starting at zero, the distinct-cell cap is equivalent to fitting
at least one of the width-`s` windows in the enumeration. -/
theorem Trace.cover_iff (trace : Trace m n source final visited) (startsAtZero : source.head = 0) :
    visited.card ≤ s ↔ ∃ left < s, ∀ p ∈ visited, (window s left).Contains p :=
  Proofs.Computability.CappedSpace.VisitedCells.cover_iff trace startsAtZero

@[simp] theorem decide_zero (m : BusyBeaver.Machine Q Γ) (accept : Q → Bool)
    [Inhabited Q] [Fintype Q] [Fintype Γ] : decide m accept 0 = false := rfl

/-- The finite disjunction decides exact acceptance by a native blank-tape
run that visits at most `s` distinct cells. -/
theorem decide_eq_true_iff (accept : Q → Bool) [Inhabited Q] [Fintype Q] [Fintype Γ] :
    decide m accept s = true ↔ AcceptsWithin m accept s :=
  Proofs.Computability.CappedSpace.VisitedCells.decide_eq_true_iff accept

/-- Including the halt, every position on a cap-respecting halting trace fits
the configuration bound for a single width-`s` window. -/
theorem length_succ_le_of_halt [Inhabited Q] [Fintype Q] [Fintype Γ]
    (trace : Trace m n BusyBeaver.Machine.initial final visited) (within : visited.card ≤ s)
    (halted : m.step final = none) : n + 1 ≤ configurationCount s Q Γ :=
  Proofs.Computability.CappedSpace.VisitedCells.length_succ_le_of_halt trace within halted

end Silmaril.Computability.CappedSpace.VisitedCells
