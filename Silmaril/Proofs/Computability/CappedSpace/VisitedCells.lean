module

public import Silmaril.Computability.CappedSpace.VisitedCells.Defs
public import Silmaril.Computability.CappedSpace.TapeWindow.Thms

public section

namespace Silmaril.Proofs.Computability.CappedSpace.VisitedCells

open Silmaril.Computability
open Silmaril.Computability.CappedSpace
open Silmaril.Computability.CappedSpace.VisitedCells
open Silmaril.Semantics.Operational (StepsN)

variable {Q Γ : Type} [Inhabited Γ] {m : BusyBeaver.Machine Q Γ}
  {n s : Nat} {source final : BusyBeaver.Config Q Γ} {visited : Finset Int}

private theorem head_adjacent {next : BusyBeaver.Config Q Γ} (step : m.step source = some next) :
    next.head = source.head - 1 ∨ next.head = source.head + 1 := by
  unfold BusyBeaver.Machine.step at step
  cases selected : m.transition source.state source.tape.head with
  | none => simp [selected] at step
  | some instruction =>
    simp only [selected, Option.map_some, Option.some.injEq] at step
    subst next
    cases instruction.move <;> simp

theorem interval (trace : Trace m n source final visited) :
    ∃ low high, low ≤ source.head ∧ source.head ≤ high ∧ visited = Finset.Icc low high := by
  induction trace with
  | nil source => exact ⟨source.head, source.head, le_rfl, le_rfl, by simp⟩
  | @cons n source next final visited step _ ih =>
    obtain ⟨low, high, lower, upper, rfl⟩ := ih
    have adjacent := head_adjacent step
    refine ⟨min low source.head, max high source.head, min_le_right .., le_max_right .., ?_⟩
    ext p
    simp only [Finset.mem_insert, Finset.mem_Icc, min_le_iff, le_max_iff]
    omega

omit [Inhabited Γ] in
theorem width_window {left : Nat} (inRange : left < s) : (window s left).width = s := by
  unfold window TapeWindow.Window.width
  dsimp
  omega

theorem cover_iff (trace : Trace m n source final visited) (startsAtZero : source.head = 0) :
    visited.card ≤ s ↔ ∃ left < s, ∀ p ∈ visited, (window s left).Contains p := by
  constructor
  · intro cap
    obtain ⟨low, high, lower, upper, exactInterval⟩ := interval trace
    rw [startsAtZero] at lower upper
    have size := Int.card_Icc_of_le (a := low) (b := high) (by omega)
    rw [← exactInterval] at size
    let left := (-low).toNat
    have leftEq : (left : Int) = -low := Int.toNat_of_nonneg (by omega)
    have leftLt : left < s := by omega
    refine ⟨left, leftLt, fun p pos => ?_⟩
    rw [exactInterval, Finset.mem_Icc] at pos
    change -(left : Int) ≤ p ∧ p ≤ ((s - 1 - left : Nat) : Int)
    omega
  · rintro ⟨left, leftLt, fits⟩
    have subset : visited ⊆ Finset.Icc (-(left : Int)) ((s - 1 - left : Nat) : Int) := by
      intro p pos
      exact Finset.mem_Icc.mpr (fits p pos)
    have size : (Finset.Icc (-(left : Int)) ((s - 1 - left : Nat) : Int)).card = s := by
      rw [Int.card_Icc]
      omega
    exact size ▸ Finset.card_le_card subset

private theorem source_mem (trace : Trace m n source final visited) : source.head ∈ visited := by
  cases trace <;> simp

private theorem to_window_path {w : TapeWindow.Window} (trace : Trace m n source final visited)
    (fits : ∀ p ∈ visited, w.Contains p) : StepsN (TapeWindow.WindowStep w m) n source final := by
  induction trace with
  | nil => exact .nil _
  | cons edge tail ih =>
    have inTail p (pos : p ∈ _) := fits p (Finset.mem_insert_of_mem pos)
    exact .cons ⟨edge, inTail _ (source_mem tail)⟩ (ih inTail)

private theorem from_window_path {w : TapeWindow.Window}
    (path : StepsN (TapeWindow.WindowStep w m) n source final) (inside : w.Contains source.head) :
    ∃ visited, Trace m n source final visited ∧ ∀ p ∈ visited, w.Contains p := by
  induction path with
  | nil source =>
    refine ⟨{source.head}, .nil source, ?_⟩
    intro p pos
    simpa only [Finset.mem_singleton.mp pos] using inside
  | cons edge _ ih =>
    obtain ⟨visited, trace, all⟩ := ih edge.2
    refine ⟨_, .cons edge.1 trace, ?_⟩
    intro p pos
    rcases Finset.mem_insert.mp pos with rfl | inTail
    · exact inside
    · exact all _ inTail

theorem decide_eq_true_iff (accept : Q → Bool) [Inhabited Q] [Fintype Q] [Fintype Γ] :
    CappedSpace.VisitedCells.decide m accept s = true ↔ AcceptsWithin m accept s := by
  rw [CappedSpace.VisitedCells.decide, List.any_eq_true]
  constructor
  · rintro ⟨left, inRange, result⟩
    obtain ⟨n, final, path, halted, accepts⟩ := (TapeWindow.decide_eq_true_iff _ _ _).mp result
    have origin : (window s left).Contains (BusyBeaver.Machine.initial : BusyBeaver.Config Q Γ).head := by
      change -(left : Int) ≤ 0 ∧ (0 : Int) ≤ ((s - 1 - left : Nat) : Int)
      omega
    obtain ⟨visited, trace, fits⟩ := from_window_path path origin
    exact ⟨n, final, visited, trace, (cover_iff trace rfl).mpr ⟨left, List.mem_range.mp inRange, fits⟩,
      halted, accepts⟩
  · rintro ⟨n, final, visited, trace, within, halted, accepts⟩
    obtain ⟨left, inRange, fits⟩ := (cover_iff trace rfl).mp within
    exact ⟨left, List.mem_range.mpr inRange,
      (TapeWindow.decide_eq_true_iff _ _ _).mpr ⟨n, final, to_window_path trace fits, halted, accepts⟩⟩

private theorem lift_window_path {w : TapeWindow.Window} (accept : Q → Bool)
    (path : StepsN (TapeWindow.WindowStep w m) n source final) {config : TapeWindow.Config w Q Γ}
    (repr : TapeWindow.Represents w config source) :
    ∃ last, StepsN ((TapeWindow.machine w m accept).CappedStep 0) n (some config) (some last) ∧
      TapeWindow.Represents w last final := by
  induction path generalizing config with
  | nil => exact ⟨config, .nil _, repr⟩
  | cons edge _ ih =>
    have agrees := TapeWindow.step_agrees m accept repr
    rw [edge.1] at agrees
    simp only [ite_eq_left edge.2] at agrees
    obtain ⟨next, taken, reprNext⟩ := agrees
    obtain ⟨last, suffix, reprLast⟩ := ih reprNext
    exact ⟨last, .cons ⟨taken, Nat.le_refl 0⟩ suffix, reprLast⟩

omit [Inhabited Γ] in
private theorem window_count (Q Γ : Type) [Fintype Q] [Fintype Γ] {left : Nat} (inRange : left < s) :
    TapeWindow.count (window s left) Q Γ = configurationCount s Q Γ := by
  unfold TapeWindow.count configurationCount
  rw [width_window inRange]

theorem length_succ_le_of_halt [Inhabited Q] [Fintype Q] [Fintype Γ]
    (trace : Trace m n BusyBeaver.Machine.initial final visited) (within : visited.card ≤ s)
    (halted : m.step final = none) : n + 1 ≤ configurationCount s Q Γ := by
  obtain ⟨left, inRange, fits⟩ := (cover_iff trace rfl).mp within
  let accept : Q → Bool := fun _ => false
  obtain ⟨last, path, repr⟩ := lift_window_path accept (to_window_path trace fits) TapeWindow.initial_represents
  have agrees := TapeWindow.step_agrees m accept repr
  rw [halted] at agrees
  rw [← window_count Q Γ inRange]
  exact Machine.length_succ_le_of_halt (TapeWindow.capBound _ _ _) ⟨path, Nat.le_refl 0⟩ agrees

omit [Inhabited Γ] in
theorem fuel_sum (s : Nat) (Q Γ : Type) [Fintype Q] [Fintype Γ] :
    ((List.range s).map fun left => TapeWindow.count (window s left) Q Γ - 1).sum =
      s * (configurationCount s Q Γ - 1) := by
  have budgets := List.map_congr_left (l := List.range s)
    (f := fun left => TapeWindow.count (window s left) Q Γ - 1) (g := fun _ => configurationCount s Q Γ - 1)
    (fun left mem => by rw [window_count Q Γ (List.mem_range.mp mem)])
  rw [budgets, List.map_const', List.length_range, List.sum_replicate_nat]

end Silmaril.Proofs.Computability.CappedSpace.VisitedCells
