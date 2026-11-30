module

public import Silmaril.Computability.CappedSpace.CountdownDriver.Defs

public section

namespace Silmaril.Proofs.Computability.CappedSpace.CountdownDriver

open Silmaril.Computability
open Silmaril.Computability.CappedSpace
open Silmaril.Computability.CappedSpace.CountdownDriver
open Silmaril.Semantics.Operational (StepsN)

namespace Seek

open Silmaril.Computability.CappedSpace.CountdownDriver.Seek

variable {w : TapeWindow.Window} {Γ : Type} [Inhabited Γ]

theorem position_inside (i : Position w) : w.Contains (w.position i) := by
  have bound := i.isLt
  unfold TapeWindow.Window.width at bound
  unfold TapeWindow.Window.Contains TapeWindow.Window.position
  omega

theorem locate {p : Int} (inside : w.Contains p) : ∃ i : Position w, w.position i = p := by
  unfold TapeWindow.Window.Contains at inside
  refine ⟨⟨(p + w.left).toNat, ?_⟩, ?_⟩
  · unfold TapeWindow.Window.width
    omega
  · unfold TapeWindow.Window.position
    dsimp
    omega

private theorem tape_ext {x y : Turing.Tape Γ} (same : ∀ p, x.nth p = y.nth p) : x = y := by
  cases x with | mk xh xl xr =>
    cases y with | mk yh yl yr =>
      have head : xh = yh := same 0
      have left : xl = yl := Turing.ListBlank.ext (fun n => same (.negSucc n))
      have right : xr = yr := Turing.ListBlank.ext (fun n => same (.ofNat (n + 1)))
      cases head; cases left; cases right; rfl

theorem step_frame {current next : Config w Γ} (edge : (machine w Γ).step current = some next)
    (p : Int) : cellAt next p = cellAt current p := by
  by_cases right : current.state.current.val < current.state.target.val
  · simp only [BusyBeaver.Machine.step, machine, dite_eq_left right, Option.map_some,
      Option.some.injEq, Turing.Tape.write_self] at edge
    subst next
    simp only [cellAt, Turing.Tape.move_right_nth]
    rw [show p - (current.head + 1) + 1 = p - current.head by omega]
  · by_cases left : current.state.target.val < current.state.current.val
    · simp only [BusyBeaver.Machine.step, machine, dite_eq_right right, dite_eq_left left,
        Option.map_some, Option.some.injEq, Turing.Tape.write_self] at edge
      subst next
      simp only [cellAt, Turing.Tape.move_left_nth]
      rw [show p - (current.head - 1) - 1 = p - current.head by omega]
    · simp only [BusyBeaver.Machine.step, machine, dite_eq_right right, dite_eq_right left, Option.map_none] at edge
      exact (Option.some_ne_none _ edge.symm).elim

theorem run_seek (start target : Position w) (tape : Turing.Tape Γ) :
    ∃ reached,
      StepsN (TapeWindow.WindowStep w (machine w Γ)) (distance start target)
        (positioned start target tape) (positioned target target reached) ∧
      (∀ p, cellAt (positioned target target reached) p = cellAt (positioned start target tape) p) ∧
      (machine w Γ).step (positioned target target reached) = none := by
  by_cases right : start.val < target.val
  · let next : Position w := ⟨start.val + 1, Nat.lt_of_le_of_lt right target.isLt⟩
    have position : w.position next = w.position start + 1 := by
      unfold TapeWindow.Window.position
      dsimp [next]
      omega
    have taken : TapeWindow.WindowStep w (machine w Γ) (positioned start target tape)
        (positioned next target (tape.move .right)) := by
      refine ⟨?_, position_inside next⟩
      have native : (machine w Γ).step (positioned start target tape) =
          some ⟨⟨next, target⟩, w.position start + 1, tape.move .right⟩ := by
        simp only [BusyBeaver.Machine.step, positioned, machine, dite_eq_left right, Option.map_some,
          Turing.Tape.write_self]
        rfl
      rw [native, ← position]
      rfl
    have smaller : distance next target + 1 = distance start target := by
      unfold distance
      dsimp [next]
      omega
    obtain ⟨reached, rest, same, halt⟩ := run_seek next target (tape.move .right)
    exact ⟨reached, smaller ▸ StepsN.cons taken rest, fun p => (same p).trans (step_frame taken.1 p), halt⟩
  · by_cases left : target.val < start.val
    · let next : Position w := ⟨start.val - 1, by have bound := start.isLt; omega⟩
      have position : w.position next = w.position start - 1 := by
        unfold TapeWindow.Window.position
        dsimp [next]
        omega
      have taken : TapeWindow.WindowStep w (machine w Γ) (positioned start target tape)
          (positioned next target (tape.move .left)) := by
        refine ⟨?_, position_inside next⟩
        have native : (machine w Γ).step (positioned start target tape) =
            some ⟨⟨next, target⟩, w.position start - 1, tape.move .left⟩ := by
          simp only [BusyBeaver.Machine.step, positioned, machine, dite_eq_right right, dite_eq_left left,
            Option.map_some, Turing.Tape.write_self]
          rfl
        rw [native, ← position]
        rfl
      have smaller : distance next target + 1 = distance start target := by
        unfold distance
        dsimp [next]
        omega
      obtain ⟨reached, rest, same, halt⟩ := run_seek next target (tape.move .left)
      exact ⟨reached, smaller ▸ StepsN.cons taken rest, fun p => (same p).trans (step_frame taken.1 p), halt⟩
    · have same : start = target := Fin.ext (by omega)
      subst target
      have zero : distance start start = 0 := by simp [distance]
      refine ⟨tape, zero.symm ▸ StepsN.nil _, fun _ => rfl, ?_⟩
      simp [BusyBeaver.Machine.step, machine, positioned]
termination_by distance start target
decreasing_by all_goals (simp only [distance]; omega)

theorem round_trip (start pivot : Position w) (tape : Turing.Tape Γ) :
    ∃ atPivot,
      StepsN (TapeWindow.WindowStep w (machine w Γ)) (distance start pivot)
        (positioned start pivot tape) (positioned pivot pivot atPivot) ∧
      (∀ p, cellAt (positioned pivot pivot atPivot) p = cellAt (positioned start pivot tape) p) ∧
      StepsN (TapeWindow.WindowStep w (machine w Γ)) (distance pivot start)
        (positioned pivot start atPivot) (positioned start start tape) := by
  obtain ⟨atPivot, toward, firstFrame, _⟩ := run_seek start pivot tape
  obtain ⟨returned, back, secondFrame, _⟩ := run_seek pivot start atPivot
  have same : returned = tape := by
    apply tape_ext
    intro offset
    have read := (secondFrame (offset + w.position start)).trans (firstFrame (offset + w.position start))
    simpa [cellAt, positioned] using read
  exact ⟨atPivot, toward, firstFrame, same ▸ back⟩

theorem round_trip_to_counter {left right digits : Nat} {head : Int} (tape : Turing.Tape Γ)
    (inside : (CountdownHandoff.workWindow left right digits).Contains head) :
    CounterTrip left right digits head tape := by
  obtain ⟨saved, position⟩ := locate inside
  obtain ⟨atCounter, toward, frame, back⟩ := round_trip saved (counterEntry left right digits) tape
  exact ⟨saved, atCounter, position, toward, frame, back⟩

end Seek

theorem runBits_eq_simulate {Config : Type*} (m : Machine Config) (cap : Nat) (source : Config)
    (bits : List Bool) : runBits m cap source bits = m.simulate cap source (BinaryCountdown.value bits) := by
  generalize counted : BinaryCountdown.value bits = fuel
  induction fuel generalizing source bits with
  | zero =>
    have exhausted : (BinaryCountdown.subtractOne bits).1 ≠ true := by
      intro ok
      have positive := (BinaryCountdown.subtractOne_spec bits).1.mp ok
      omega
    rw [runBits, Machine.simulate]
    by_cases within : m.space source ≤ cap
    · rw [ite_eq_left within, ite_eq_left within]
      cases m.step source <;> simp [exhausted]
    · rw [ite_eq_right within, ite_eq_right within]
  | succ fuel ih =>
    have enough : (BinaryCountdown.subtractOne bits).1 = true :=
      (BinaryCountdown.subtractOne_spec bits).1.mpr (by omega)
    rw [runBits, Machine.simulate]
    by_cases within : m.space source ≤ cap
    · rw [ite_eq_left within, ite_eq_left within]
      cases step : m.step source with
      | none => rfl
      | some target =>
        simp only [dite_eq_left enough]
        exact ih target _ (by rw [(BinaryCountdown.subtractOne_spec bits).2.1, counted]; omega)
    · rw [ite_eq_right within, ite_eq_right within]

theorem runBits_window_advance {Q Γ : Type} [Inhabited Γ]
    {w : TapeWindow.Window} {m : BusyBeaver.Machine Q Γ} (accept : Q → Bool)
    {c next : TapeWindow.Config w Q Γ} {bits : List Bool}
    (positive : 0 < BinaryCountdown.value bits) (advance : TapeWindow.step w m c = some (some next)) :
    runBits (TapeWindow.machine w m accept) 0 (some c) bits =
      runBits (TapeWindow.machine w m accept) 0 (some next) (BinaryCountdown.subtractOne bits).2 := by
  have within : (TapeWindow.machine w m accept).space (some c) ≤ 0 := Nat.le_refl _
  have taken : (TapeWindow.machine w m accept).step (some c) = some (some next) := advance
  have ok := (BinaryCountdown.subtractOne_spec bits).1.mpr positive
  rw [runBits, ite_eq_left within, taken]
  exact dite_eq_left ok

end Silmaril.Proofs.Computability.CappedSpace.CountdownDriver
