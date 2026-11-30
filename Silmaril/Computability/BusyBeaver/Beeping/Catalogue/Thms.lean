module

public import Silmaril.Computability.BusyBeaver.Beeping.Catalogue.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Beeping.Catalogue.Trace

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.BeepingCatalogue

theorem Point.QuietWithin.noOccurrence {p : Point} {n : Nat} (h : p.QuietWithin n) :
    ¬ p.BeepsWithin n :=
  Proofs.not_beepsWithin_of_quietWithin h

theorem TraceMap.beepAt_add {p q : Point} (edge : TraceMap p q) {t : Nat}
    (h : p.beepAt t = true) : q.beepAt (edge.offset + t) = true :=
  Proofs.transport_occurrence edge h

/-- Carry the observed time and its upper bound along a proved suffix alignment. -/
def TraceMap.mapOccurrence {p q : Point} (edge : TraceMap p q) {n : Nat}
    (w : Occurrence p n) : Occurrence q (edge.offset + n) :=
  ⟨edge.offset + w.time, Nat.add_le_add_left w.within _, edge.beepAt_add w.beep⟩

theorem TraceMap.beepsWithin {p q : Point} (edge : TraceMap p q) {n : Nat}
    (h : p.BeepsWithin n) : q.BeepsWithin (edge.offset + n) :=
  h.elim fun w => ⟨edge.mapOccurrence w⟩

theorem native_runFrom_agrees {Q Γ : Type} [Inhabited Γ] [DecidableEq Q]
    (m : BeepingMachine Q Γ) {start next : Config Q Γ} {offset : Nat}
    (h : m.machine.runFrom offset start = some next) (t : Nat) :
    (native m start).beepAt (offset + (t + 1)) = (native m next).beepAt (t + 1) :=
  Proofs.runFrom_agrees m h t

/-- A recorded live configuration gives a trace map back to its starting run. -/
def nativeSuffix {Q Γ : Type} [Inhabited Γ] [DecidableEq Q]
    (m : BeepingMachine Q Γ) {start next : Config Q Γ} {offset : Nat}
    (h : m.machine.runFrom offset start = some next) : TraceMap (native m next) (native m start) :=
  ⟨offset, native_runFrom_agrees m h⟩

end Silmaril.Computability.BusyBeaver.BeepingCatalogue
