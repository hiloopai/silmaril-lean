module

public import Silmaril.Computability.BusyBeaver.Beeping.Catalogue.Examples.Defs
public import Silmaril.Computability.BusyBeaver.Beeping.Catalogue.Thms
public import Silmaril.Computability.BusyBeaver.Beeping.Thms
import Silmaril.Proofs.Computability.BusyBeaver.Beeping.Catalogue.Examples

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.BeepingCatalogue.Examples

theorem collatz_quiet : collatz.QuietWithin 15 :=
  (CollatzTM.Sequential.beeping.lastBeepWithin_eq_none_iff 15).mp (by decide +kernel)

def collatz_beep : Occurrence collatz 16 :=
  ⟨16, Nat.le_refl _, by decide +kernel⟩

theorem firstOnly_silent : firstOnly.SilentAfter 1 := Proofs.firstOnly_silent

theorem never_beeps : never.NeverBeeps := Proofs.never_beeps

theorem perpetual_infinitelyOften : perpetual.InfinitelyOften := Proofs.perpetual_infinitelyOften

def driftToStart : TraceMap perpetualOne perpetual :=
  nativeSuffix driftFromTrue (offset := 1) (start := driftStart) (next := driftOne) rfl

def driftToOne : TraceMap perpetualTwo perpetualOne :=
  nativeSuffix driftFromTrue (offset := 1) (start := driftOne) (next := driftTwo) rfl

/-- The composed observation retains the native attempt count starting from the blank tape. -/
def driftToBlank : TraceMap perpetualTwo perpetual := driftToOne.comp driftToStart

def driftRestartBeep : Occurrence perpetualTwo 1 := ⟨1, Nat.le_refl _, rfl⟩

def driftBeepAtThree : Occurrence perpetual 3 := driftToBlank.mapOccurrence driftRestartBeep

def catalogue : List Row :=
  [⟨"collatz.attempt-15", collatz, .quietWithin 15 collatz_quiet⟩,
   ⟨"collatz.attempt-16", collatz, .occurredWithin 16 collatz_beep⟩,
   ⟨"collatz.unbounded", collatz, .unclassified⟩,
   ⟨"drift.first-only", firstOnly, .silentAfter 1 firstOnly_silent⟩,
   ⟨"drift.never", never, .neverBeeps never_beeps⟩,
   ⟨"drift.perpetual", perpetual, .infinitelyOften perpetual_infinitelyOften⟩,
   ⟨"drift.restart-at-two", perpetualTwo, .occurredWithin 1 driftRestartBeep⟩,
   ⟨"drift.attempt-three", perpetual, .occurredWithin 3 driftBeepAtThree⟩]

end Silmaril.Computability.BusyBeaver.BeepingCatalogue.Examples
