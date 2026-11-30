module

public import Silmaril.Computability.CappedSpace.CountdownHandoff.Defs
public import Silmaril.Computability.CappedSpace.BinaryCountdown.Thms
public import Silmaril.Computability.CappedSpace.TapeWindow.Thms
import Silmaril.Proofs.Computability.CappedSpace.CountdownHandoff

public section

namespace Silmaril.Computability.CappedSpace.CountdownHandoff

theorem work_width (left right digits : Nat) :
    (workWindow left right digits).width = max 1 left + max (digits + 1) right :=
  Proofs.Computability.CappedSpace.CountdownHandoff.work_width left right digits

theorem work_width_bound (left right digits : Nat) :
    (workWindow left right digits).width ≤ left + right + digits + 2 := by
  rw [work_width]
  omega

/-- Bound for a prepared cutoff whose simulator data fits within `width` cells. -/
theorem cutoff_width_bound {left right width : Nat} (count : Nat) (fits : left + right ≤ width) :
    (workWindow left right (BinaryCountdown.cutoffBits count).length).width ≤ width + (count - 1).log2 + 3 := by
  have size := work_width_bound left right (BinaryCountdown.cutoffBits count).length
  rw [(BinaryCountdown.cutoffBits_spec count).1] at size ⊢
  omega

variable {Q Γ : Type} [Inhabited Γ]

theorem prepare_views (q : Q) (anchor : Int) (left right : List Γ) (bits : List Bool) :
    counterView .borrow (prepare q left right bits) = BinaryCountdown.input bits ∧
    simulatorView q anchor (prepare q left right bits) = simulatorSource q anchor left right :=
  Proofs.Computability.CappedSpace.CountdownHandoff.prepare_views q anchor left right bits

theorem prepared_width (left right : List Γ) (bits : List Bool) :
    (pack [.lower] left).length + (pack (bits.map BinaryCountdown.Symbol.bit ++ [.upper]) right).length =
      (workWindow left.length right.length bits.length).width := by
  simp [work_width, Proofs.Computability.CappedSpace.CountdownHandoff.pack_length]

theorem prepare_inside (q : Q) (left right : List Γ) (bits : List Bool) :
    (workWindow left.length right.length bits.length).Contains (prepare q left right bits).head := by
  change -(↑(left.length - 1) : Int) ≤ 1 ∧ (1 : Int) ≤ ↑(max (bits.length + 1) right.length)
  omega

theorem run_counter (window : TapeWindow.Window) (anchor : Int) (m : BusyBeaver.Machine Q Γ)
    (q : Q) (left right : List Γ) (bits : List Bool) :
    ∃ n middle, CounterRun window anchor m q left right bits n middle :=
  Proofs.Computability.CappedSpace.CountdownHandoff.run_counter window anchor m q left right bits

theorem run_round (window : TapeWindow.Window) (anchor : Int) (m : BusyBeaver.Machine Q Γ)
    (q : Q) (left right : List Γ) (bits : List Bool) {target : BusyBeaver.Config Q Γ}
    (positive : 0 < BinaryCountdown.value bits)
    (edge : TapeWindow.WindowStep window m (simulatorSource q anchor left right) target) :
    Round window anchor m q left right bits target :=
  Proofs.Computability.CappedSpace.CountdownHandoff.run_round window anchor m q left right bits positive edge

/-- A successful finite-window step is realized by the prepared native round,
with the successor represented by its simulator track. -/
theorem run_window_round {w : TapeWindow.Window} {m : BusyBeaver.Machine Q Γ}
    {q : Q} {anchor : Int} {left right : List Γ} {bits : List Bool} {c next : TapeWindow.Config w Q Γ}
    (repr : TapeWindow.Represents w c (simulatorSource q anchor left right))
    (positive : 0 < BinaryCountdown.value bits) (advance : TapeWindow.step w m c = some (some next)) :
    ∃ target, Round w anchor m q left right bits target ∧ TapeWindow.Represents w next target :=
  Proofs.Computability.CappedSpace.CountdownHandoff.run_window_round repr positive advance

end Silmaril.Computability.CappedSpace.CountdownHandoff
