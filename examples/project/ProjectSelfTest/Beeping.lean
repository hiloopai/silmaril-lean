module

public import Silmaril.Computability.BusyBeaver.Beeping.Catalogue.Examples.Thms
public import Silmaril.Project.Defs

/-! # Beeping catalogue rows

The first two rows concern the same native Collatz trace. Its exit signal
appears at attempt 16, after the quiet prefix through attempt 15. The
infinitely-often proposition for this trace stays open.
-/

namespace ProjectSelfTest.Beeping

open Silmaril.Computability.BusyBeaver.BeepingCatalogue
open Silmaril.Computability.BusyBeaver.BeepingCatalogue.Examples

@[problem "silmaril.selftest.beeping.collatz.prefix_15"
  (title := "A Collatz beep occurs by attempt 15")]
public def collatzPrefix15 : Prop := collatz.BeepsWithin 15

@[refutes "silmaril.selftest.beeping.collatz.prefix_15"]
public theorem collatzPrefix15_miss : ¬ collatzPrefix15 := collatz_quiet.noOccurrence

@[problem "silmaril.selftest.beeping.collatz.attempt_16"
  (title := "The Collatz machine beeps on attempt 16")]
public def collatzAttempt16 : Prop := collatz.beepAt 16 = true

@[solves "silmaril.selftest.beeping.collatz.attempt_16"]
public theorem collatzAttempt16_checked : collatzAttempt16 := collatz_beep.beep

@[problem "silmaril.selftest.beeping.collatz.infinitely_often" (expect := OPN)
  (title := "The sequential Collatz machine beeps arbitrarily late")]
public def collatzInfinitelyOften : Prop := collatz.InfinitelyOften

@[problem "silmaril.selftest.beeping.drift.silent_after_one"
  (title := "The drifting machine observed at false is silent after attempt one")]
public def driftSilentAfterOne : Prop := firstOnly.SilentAfter 1

@[solves "silmaril.selftest.beeping.drift.silent_after_one"]
public theorem driftSilentAfterOne_checked : driftSilentAfterOne := firstOnly_silent

@[problem "silmaril.selftest.beeping.drift.never"
  (title := "Restarting the false-state observation after the first move gives no beeps")]
public def driftNeverBeeps : Prop := never.NeverBeeps

@[solves "silmaril.selftest.beeping.drift.never"]
public theorem driftNeverBeeps_checked : driftNeverBeeps := never_beeps

@[problem "silmaril.selftest.beeping.drift.infinitely_often"
  (title := "The drifting machine observed at true beeps arbitrarily late")]
public def driftInfinitelyOften : Prop := perpetual.InfinitelyOften

@[solves "silmaril.selftest.beeping.drift.infinitely_often"]
public theorem driftInfinitelyOften_checked : driftInfinitelyOften := perpetual_infinitelyOften

@[problem "silmaril.selftest.beeping.drift.restart_transport"
  (title := "Two one-step restarts align the drifting machine's beep trace and carry a beep bound")]
public def driftRestartTransport : Prop :=
  (∀ t, perpetual.beepAt (2 + (t + 1)) = perpetualTwo.beepAt (t + 1)) ∧
    perpetual.BeepsWithin 3

@[solves "silmaril.selftest.beeping.drift.restart_transport"]
public theorem driftRestartTransport_checked : driftRestartTransport :=
  ⟨driftToBlank.agrees, ⟨driftBeepAtThree⟩⟩

end ProjectSelfTest.Beeping

silmaril group silmaril.selftest.beeping
  (title := "Checked beeping observations and trace transport")
  (children := [silmaril.selftest.beeping.collatz.prefix_15,
    silmaril.selftest.beeping.collatz.attempt_16, silmaril.selftest.beeping.collatz.infinitely_often,
    silmaril.selftest.beeping.drift.silent_after_one, silmaril.selftest.beeping.drift.never,
    silmaril.selftest.beeping.drift.infinitely_often, silmaril.selftest.beeping.drift.restart_transport])
