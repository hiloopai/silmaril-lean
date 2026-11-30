module

public import Silmaril.Computability.CollatzTM.Sequential.Defs
public import Silmaril.Computability.Collatz.Defs
import Silmaril.Proofs.Computability.CollatzTM.Sequential.Trace

public section

namespace Silmaril.Computability.CollatzTM.Sequential

open BusyBeaver

/-- The executable counter advances by exactly the signal on the next attempted instruction. -/
theorem count_succ (c : Config State Cell) (t : Nat) :
    beepCountFrom c (t + 1) = beepCountFrom c t + (beeping.beepAtFrom c (t + 1)).toNat :=
  Proofs.count_succ c t

/-- The arithmetic predicate used to verify the scratch machine agrees with the pure orbit spec. -/
theorem reaches_one_iff_orbit_halts (n : Nat) : ReachesOne n ↔ Collatz.OrbitHalts n :=
  Proofs.reaches_one_iff_orbit_halts n

/-- A finite prefix with at least `k` physical beeps exists exactly when the pure sequential
specification emits at least `k` beeps. -/
theorem emits_at_least_iff (k : Nat) : (∃ fuel, k ≤ beepCount fuel) ↔ Collatz.EmitsAtLeast k :=
  Proofs.emits_at_least_iff k

/-- The blank-tape run beeps at arbitrarily late times exactly when the full conjecture holds. -/
theorem infinitely_often_iff : beeping.InfinitelyOften ↔ Collatz.Conjecture :=
  Proofs.infinitely_often_iff

/-- Exactly `k` exits from `beep`, followed by silence, characterize `k + 1` as the least
positive input whose ordinary orbit never visits one. -/
theorem emits_exactly_iff_least_counterexample (k : Nat) :
    EmitsExactly k ↔ LeastCounterexample (k + 1) :=
  Proofs.emits_exactly_iff_least_counterexample k

/-- Every finite prefix of the blank-tape run succeeds, including prefixes in a silent suffix. -/
theorem live (fuel : Nat) : machine.runFrom fuel Machine.initial ≠ none := Proofs.live fuel

end Silmaril.Computability.CollatzTM.Sequential
