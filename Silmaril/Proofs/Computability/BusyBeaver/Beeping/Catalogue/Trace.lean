module

public import Silmaril.Computability.BusyBeaver.Beeping.Catalogue.Defs
public import Silmaril.Computability.BusyBeaver.Thms

public section

namespace Silmaril.Computability.BusyBeaver.BeepingCatalogue.Proofs

theorem not_beepsWithin_of_quietWithin {p : Point} {n : Nat} (h : p.QuietWithin n) :
    ¬ p.BeepsWithin n := by
  rintro ⟨w⟩
  exact Bool.false_ne_true ((h w.time w.within).symm.trans w.beep)

theorem transport_occurrence {p q : Point} (edge : TraceMap p q) {t : Nat}
    (hbeep : p.beepAt t = true) :
    q.beepAt (edge.offset + t) = true := by
  cases t with
  | zero => exact False.elim (Bool.false_ne_true ((p.format.zero p.problem).symm.trans hbeep))
  | succ t => exact (edge.agrees t).trans hbeep

theorem runFrom_agrees {Q Γ : Type} [Inhabited Γ] [DecidableEq Q]
    (m : BeepingMachine Q Γ) {start next : Config Q Γ} {offset : Nat}
    (h : m.machine.runFrom offset start = some next) (t : Nat) :
    (native m start).beepAt (offset + (t + 1)) = (native m next).beepAt (t + 1) := by
  change (m.machine.runFrom (offset + t) start).any _ = (m.machine.runFrom t next).any _
  rw [m.machine.runFrom_add, h]
  rfl

end Silmaril.Computability.BusyBeaver.BeepingCatalogue.Proofs
