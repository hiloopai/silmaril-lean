module

public import Silmaril.Computability.CappedSpace.CountdownDriver.Defs
public import Silmaril.Computability.CappedSpace.CountdownHandoff.Thms
import Silmaril.Proofs.Computability.CappedSpace.CountdownDriver

public section

namespace Silmaril.Computability.CappedSpace.CountdownDriver

open Silmaril.Semantics.Operational (StepsN)

namespace Seek

theorem position_inside {w : TapeWindow.Window} (i : Position w) : w.Contains (w.position i) :=
  Proofs.Computability.CappedSpace.CountdownDriver.Seek.position_inside i

theorem counterEntry_position (left right digits : Nat) :
    (CountdownHandoff.workWindow left right digits).position (counterEntry left right digits) = 1 := by
  change (↑((CountdownHandoff.workWindow left right digits).left + 1) : Int) -
    ↑(CountdownHandoff.workWindow left right digits).left = 1
  omega

variable {w : TapeWindow.Window} {Γ : Type} [Inhabited Γ]

theorem step_frame {current next : Config w Γ} (edge : (machine w Γ).step current = some next) (p : Int) :
    cellAt next p = cellAt current p :=
  Proofs.Computability.CappedSpace.CountdownDriver.Seek.step_frame edge p

/-- An exact native seek inside the physical window. Every absolute cell is
preserved, so instantiating the symbol with a pair preserves both tracks. -/
theorem run_seek (start target : Position w) (tape : Turing.Tape Γ) :
    ∃ reached,
      StepsN (TapeWindow.WindowStep w (machine w Γ)) (distance start target)
        (positioned start target tape) (positioned target target reached) ∧
      (∀ p, cellAt (positioned target target reached) p = cellAt (positioned start target tape) p) ∧
      (machine w Γ).step (positioned target target reached) = none :=
  Proofs.Computability.CappedSpace.CountdownDriver.Seek.run_seek start target tape

/-- Seek from any in-window simulator head to the original counter at
coordinate one, then return to exactly that head and tape. -/
theorem round_trip_to_counter {left right digits : Nat} {head : Int} (tape : Turing.Tape Γ)
    (inside : (CountdownHandoff.workWindow left right digits).Contains head) :
    CounterTrip left right digits head tape :=
  Proofs.Computability.CappedSpace.CountdownDriver.Seek.round_trip_to_counter tape inside

end Seek

theorem runBits_eq_simulate {Config : Type*} (m : Machine Config) (cap : Nat) (source : Config)
    (bits : List Bool) : runBits m cap source bits = m.simulate cap source (BinaryCountdown.value bits) :=
  Proofs.Computability.CappedSpace.CountdownDriver.runBits_eq_simulate m cap source bits

variable {Q Γ : Type} [Inhabited Γ]

/-- The prepared binary-word reference loop has the same Boolean result as
the fixed-window decider. This theorem concerns the reference loop. -/
theorem decideWindow_eq (w : TapeWindow.Window) (m : BusyBeaver.Machine Q Γ) (accept : Q → Bool)
    [Inhabited Q] [Fintype Q] [Fintype Γ] : decideWindow w m accept = TapeWindow.decide w m accept := by
  unfold decideWindow TapeWindow.decide Machine.decide
  rw [runBits_eq_simulate, (BinaryCountdown.cutoffBits_spec _).2]

/-- One live reference iteration agrees with the prepared native handoff and
recurs on its simulated successor and decremented word. -/
theorem window_iteration {w : TapeWindow.Window} {m : BusyBeaver.Machine Q Γ} (accept : Q → Bool)
    {q : Q} {anchor : Int} {left right : List Γ} {bits : List Bool} {c next : TapeWindow.Config w Q Γ}
    (repr : TapeWindow.Represents w c (CountdownHandoff.simulatorSource q anchor left right))
    (positive : 0 < BinaryCountdown.value bits) (advance : TapeWindow.step w m c = some (some next)) :
    ∃ target, CountdownHandoff.Round w anchor m q left right bits target ∧ TapeWindow.Represents w next target ∧
      runBits (TapeWindow.machine w m accept) 0 (some c) bits =
        runBits (TapeWindow.machine w m accept) 0 (some next) (BinaryCountdown.subtractOne bits).2 := by
  obtain ⟨target, round, nextRepr⟩ := CountdownHandoff.run_window_round repr positive advance
  exact ⟨target, round, nextRepr,
    Proofs.Computability.CappedSpace.CountdownDriver.runBits_window_advance accept positive advance⟩

/-- The physical successor of a guarded simulator handoff can reach the fixed
counter entry and return without changing either tape track. -/
theorem round_trip_after_step {window : TapeWindow.Window} {anchor : Int} {m : BusyBeaver.Machine Q Γ}
    {left right digits : Nat} {middle final : CountdownHandoff.Config Q Γ}
    (step : TapeWindow.WindowStep (CountdownHandoff.workWindow left right digits)
      (CountdownHandoff.machine window anchor m) middle final) :
    Seek.CounterTrip left right digits final.head final.tape :=
  Seek.round_trip_to_counter final.tape step.2

end Silmaril.Computability.CappedSpace.CountdownDriver
