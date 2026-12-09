module

public import Silmaril.Automata.MaurerInstitution.Examples.Defs

/-! The same program on three interfaces, and a failure on its second step. -/

public section

namespace Silmaril.Automata.MaurerInstitution.Examples

open Silmaril.Semantics Silmaril.Semantics.MaurerExamples

theorem operation_pair (b : Bool) :
    Sat (computer Bit.computer)
      (.triple (holds b) [Bit.operation .flip, Bit.operation .flip] (holds b)) := by
  rw [computer_triple]
  exact fun s h => by rw [Bit.run_flip_flip]; exact h

theorem action_pair :
    Sat (machine Bit.machine) (.exact (holds false) [.flip, .flip] [true, false] (holds false)) := by
  rw [machine_exact]
  rintro s rfl
  exact ⟨Bit.replies_flip_flip _, rfl⟩

theorem panel_pair : Sat panel roundTrip :=
  (sat_map_iff buttons (machine Bit.machine) roundTrip).mp action_pair

theorem panel_run :
    panel.run [false, true] (panel.name false) = some (panel.name false, [true, false]) := by
  obtain ⟨t, hr, rfl⟩ := (sat_exact_iff panel ..).mp panel_pair (panel.name false) rfl
  exact hr

/-- The second button hits UB. The successful prefix supplies no completed trace. -/
theorem guarded_run : guardedPanel.run [false, true] (Bit.state false) = none := rfl

theorem guarded_fails : ¬ Sat guardedPanel roundTrip :=
  not_sat_of_ub guardedPanel (s := Bit.state false) rfl
    ((guardedPanel.run_none_iff _ _).mp guarded_run)

/-- The relational machine sees only the transition graph. -/
theorem inverted_graph : (panel.observe Bool.not).graph = panel.graph := rfl

theorem inverted_fails : ¬ Sat (panel.observe Bool.not) roundTrip := by
  intro h
  obtain ⟨_, hu, _⟩ := (sat_exact_iff (panel.observe Bool.not) ..).mp h (panel.name false) rfl
  rw [Model.run_observe, panel_run] at hu; cases hu

end Silmaril.Automata.MaurerInstitution.Examples
