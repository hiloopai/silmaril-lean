module

public import Silmaril.Computability.Collatz.Defs
import Silmaril.Proofs.Computability.Collatz.Iteration
import Silmaril.Proofs.Computability.Collatz.Search

public section

namespace Silmaril.Computability.Collatz

/-- The bounded per-input loop stops exactly when an iterate within the bound equals 1. -/
theorem haltsWithin_eq_true (fuel n : Nat) :
    haltsWithin fuel n = true ↔ ∃ k ≤ fuel, iterate k n = 1 :=
  Proofs.Computability.Collatz.haltsWithin_eq_true fuel n

/-- The per-input loop halts exactly when its orbit reaches 1. -/
theorem orbitHalts_iff (n : Nat) : OrbitHalts n ↔ ∃ k, iterate k n = 1 :=
  Proofs.Computability.Collatz.orbitHalts_iff n

/-- The full conjecture is universal halting of the per-input loop over positive inputs. -/
theorem conjecture_iff_all_inputs_halt :
    Conjecture ↔ ∀ n, 0 < n → OrbitHalts n := by
  simp only [Conjecture, orbitHalts_iff]

/-- The first `k` beeps occur exactly when all the inputs from 1 through `k` halt. -/
theorem emitsAtLeast_iff (k : Nat) :
    EmitsAtLeast k ↔ ∀ n, 0 < n → n ≤ k → OrbitHalts n :=
  Proofs.Computability.Collatz.emitsAtLeast_iff k

/-- The sequential loop emits infinitely often exactly when the full conjecture holds. -/
theorem emitsInfinitely_iff : (∀ k, EmitsAtLeast k) ↔ Conjecture := by
  rw [conjecture_iff_all_inputs_halt]
  exact ⟨fun h n hn => (emitsAtLeast_iff n).mp (h n) n hn (Nat.le_refl n),
    fun h k => (emitsAtLeast_iff k).mpr fun n hn _ => h n hn⟩

/-- The sequential loop emits a finite number of beeps exactly when a counterexample exists. -/
theorem eventuallyQuiet_iff :
    (∃ k, EmitsAtLeast k ∧ ¬ EmitsAtLeast (k + 1)) ↔ ∃ n, IsCounterexample n :=
  Proofs.Computability.Collatz.eventuallyQuiet_iff

/-- Every ordinary iterate of a positive input is positive. -/
theorem iterate_pos {k n : Nat} (hn : 0 < n) : 0 < iterate k n :=
  Proofs.Computability.Collatz.iterate_pos hn

/-- A shortcut step counts as one ordinary update on an even input and two on an odd input. -/
theorem acceleratedStep_eq_iterate (n : Nat) :
    acceleratedStep n = if n % 2 = 0 then iterate 1 n else iterate 2 n :=
  Proofs.Computability.Collatz.acceleratedStep_eq_iterate n

/-- The executable checker accepts exactly the specified cycle certificates. -/
theorem checkCycle_eq_true (w : CycleWitness) :
    checkCycle w = true ↔ IsNontrivialCycle w :=
  Proofs.Computability.Collatz.checkCycle_eq_true w

/-- A positive cycle avoiding 1 gives a counterexample, even beyond its first lap. -/
theorem counterexample_of_cycle {w : CycleWitness} (h : IsNontrivialCycle w) :
    IsCounterexample w.start :=
  Proofs.Computability.Collatz.counterexample_of_cycle h

/-- The diagonal enumerates all positive pairs with the specified sum. -/
theorem mem_diagonal_iff {w : CycleWitness} {d : Nat} :
    w ∈ diagonal d ↔ 0 < w.start ∧ 0 < w.period ∧ w.start + w.period = d + 2 :=
  Proofs.Computability.Collatz.mem_diagonal_iff

/-- The next diagonal is searched only while there has been no hit. -/
theorem searchWithin_succ (stages : Nat) :
    searchWithin (stages + 1) =
      (searchWithin stages).orElse (fun _ => searchStage stages) :=
  Proofs.Computability.Collatz.searchWithin_succ stages

/-- Once found, the first witness persists when the search bound is increased. -/
theorem searchWithin_persistent {stages more : Nat} {w : CycleWitness}
    (hle : stages ≤ more) (h : searchWithin stages = some w) :
    searchWithin more = some w :=
  Proofs.Computability.Collatz.searchWithin_persistent hle h

/-- Every bounded hit is a valid cycle within the searched sum bound. -/
theorem searchWithin_sound {stages : Nat} {w : CycleWitness}
    (h : searchWithin stages = some w) :
    IsNontrivialCycle w ∧ w.start + w.period ≤ stages + 1 :=
  Proofs.Computability.Collatz.searchWithin_sound h

/-- Exhausting a bounded search rules out precisely the cycles within its sum bound. -/
theorem searchWithin_eq_none_iff (stages : Nat) :
    searchWithin stages = none ↔
      ∀ w, w.start + w.period ≤ stages + 1 → ¬ IsNontrivialCycle w :=
  Proofs.Computability.Collatz.searchWithin_eq_none_iff stages

/-- Every return of the unbounded search gives a genuine positive counterexample. -/
theorem returns_counterexample {w : CycleWitness} (h : Returns w) :
    IsCounterexample w.start := by
  obtain ⟨stages, hhit⟩ := h
  exact counterexample_of_cycle (searchWithin_sound hhit).1

/-- The unbounded search returns exactly when a nontrivial positive cycle exists. -/
theorem exists_returns_iff : (∃ w, Returns w) ↔ ∃ w, IsNontrivialCycle w :=
  Proofs.Computability.Collatz.exists_returns_iff

end Silmaril.Computability.Collatz
