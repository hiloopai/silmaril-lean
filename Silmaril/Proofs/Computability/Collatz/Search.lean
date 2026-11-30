module

public import Silmaril.Computability.Collatz.Defs
import Init.Data.List.Find
import Init.Data.List.Nat.Range
import Init.Omega

public section

namespace Silmaril.Proofs.Computability.Collatz

open Silmaril.Computability.Collatz

theorem iterate_pos {k n : Nat} (hn : 0 < n) : 0 < iterate k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    unfold step
    split <;> omega

theorem acceleratedStep_eq_iterate (n : Nat) :
    acceleratedStep n = if n % 2 = 0 then iterate 1 n else iterate 2 n := by
  by_cases h : n % 2 = 0
  · simp [acceleratedStep, iterate, step, h]
  · have heven : (3 * n + 1) % 2 = 0 := by omega
    simp [acceleratedStep, iterate, step, h, heven]

private theorem iterateUnlessOne_eq_some {k n m : Nat} :
    iterateUnlessOne k n = some m ↔
      iterate k n = m ∧ ∀ i < k, iterate i n ≠ 1 := by
  induction k generalizing n with
  | zero => simp [iterateUnlessOne, iterate]
  | succ k ih =>
    by_cases hn : n = 1
    · subst n
      have hnone : iterateUnlessOne (k + 1) 1 = none := rfl
      rw [hnone]
      simp only [reduceCtorEq, false_iff]
      exact fun h => h.2 0 (Nat.zero_lt_succ k) rfl
    · simp only [iterateUnlessOne, ite_eq_right hn, ih, iterate]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · intro h i hi
        cases i with
        | zero => exact hn
        | succ i => exact h i (Nat.lt_of_succ_lt_succ hi)
      · intro h i hi
        exact h (i + 1) (Nat.succ_lt_succ hi)

theorem checkCycle_eq_true (w : CycleWitness) :
    checkCycle w = true ↔ IsNontrivialCycle w := by
  simp [checkCycle, IsNontrivialCycle, iterateUnlessOne_eq_some, and_assoc]

private theorem iterate_add (a b n : Nat) :
    iterate (a + b) n = iterate b (iterate a n) := by
  induction a generalizing n with
  | zero => simp [iterate]
  | succ a ih => simpa only [Nat.succ_add, iterate] using ih (step n)

theorem counterexample_of_cycle {w : CycleWitness} (h : IsNontrivialCycle w) :
    IsCounterexample w.start := by
  obtain ⟨hstart, hperiod, hreturn, havoid⟩ := h
  refine ⟨hstart, fun k => ?_⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < w.period
    · exact havoid k hk
    · have hsplit : w.period + (k - w.period) = k := by omega
      have hsmaller : k - w.period < k := by omega
      rw [← hsplit, iterate_add, hreturn]
      exact ih (k - w.period) hsmaller

theorem mem_diagonal_iff {w : CycleWitness} {d : Nat} :
    w ∈ diagonal d ↔ 0 < w.start ∧ 0 < w.period ∧ w.start + w.period = d + 2 := by
  rcases w with ⟨start, period⟩
  simp only [diagonal, List.mem_map, List.mem_range, CycleWitness.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    omega
  · rintro ⟨hstart, hperiod, hsum⟩
    exact ⟨start - 1, by omega, by omega, by omega⟩

theorem searchWithin_succ (stages : Nat) :
    searchWithin (stages + 1) =
      (searchWithin stages).orElse (fun _ => searchStage stages) := by
  simp [searchWithin, List.range_succ, List.findSome?_append]

theorem searchWithin_persistent {stages more : Nat} {w : CycleWitness}
    (hle : stages ≤ more) (h : searchWithin stages = some w) :
    searchWithin more = some w := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction extra with
  | zero => exact h
  | succ extra ih =>
    rw [Nat.add_succ, searchWithin_succ, ih]
    rfl

theorem searchWithin_sound {stages : Nat} {w : CycleWitness}
    (h : searchWithin stages = some w) :
    IsNontrivialCycle w ∧ w.start + w.period ≤ stages + 1 := by
  obtain ⟨d, hd, hhit⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨(checkCycle_eq_true w).mp (List.find?_some hhit), ?_⟩
  have hsum := (mem_diagonal_iff.mp (List.mem_of_find?_eq_some hhit)).2.2
  have hd' := List.mem_range.mp hd
  omega

theorem searchWithin_eq_none_iff (stages : Nat) :
    searchWithin stages = none ↔
      ∀ w, w.start + w.period ≤ stages + 1 → ¬ IsNontrivialCycle w := by
  simp only [searchWithin, List.findSome?_eq_none_iff, List.mem_range, searchStage,
    List.find?_eq_none, checkCycle_eq_true]
  constructor
  · intro h w hsum hcycle
    let d := w.start + w.period - 2
    have hstart := hcycle.1
    have hperiod := hcycle.2.1
    have hd : d < stages := by
      dsimp [d]
      omega
    have hw : w ∈ diagonal d :=
      mem_diagonal_iff.mpr ⟨hstart, hperiod, by
        dsimp [d]
        omega⟩
    exact h d hd w hw hcycle
  · intro h d hd w hw
    have hsum := (mem_diagonal_iff.mp hw).2.2
    exact h w (by omega)

theorem exists_returns_iff : (∃ w, Returns w) ↔ ∃ w, IsNontrivialCycle w := by
  constructor
  · rintro ⟨w, stages, h⟩
    exact ⟨w, (searchWithin_sound h).1⟩
  · rintro ⟨w, hw⟩
    let stages := w.start + w.period - 1
    cases h : searchWithin stages with
    | none =>
      have hbound : w.start + w.period ≤ stages + 1 := by
        dsimp [stages]
        omega
      exact False.elim (searchWithin_eq_none_iff stages |>.mp h w hbound hw)
    | some found => exact ⟨found, stages, h⟩

end Silmaril.Proofs.Computability.Collatz
