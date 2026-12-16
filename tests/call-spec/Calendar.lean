module

import Silmaril.Numeric.Julian.Thms
import Silmaril.Numeric.JulianDate.Thms

/-! Whole-second dates, invalid input, snapshot writes and ordered effects. -/

open Silmaril.Numeric.JulianDate Silmaril.Semantics.CallSpec

open Silmaril.Numeric.Julian

-- JD zero is at noon. Before noon the quotient is negative.
example : encode? ⟨⟨-4712, 1, 1⟩, 43200⟩ = some 0 := by
  simp only [encode?, CivilDate.january1_toEpochDay?]
  decide +kernel

private theorem beforeNoon : encode? ⟨⟨-4712, 1, 1⟩, 43199⟩ = some (-1) := by
  simp only [encode?, CivilDate.january1_toEpochDay?]
  decide +kernel

example : encode? ⟨⟨1900, 2, 29⟩, 86399⟩ ≠ none := by
  simp [encode?_eq_none_iff, Stamp.Valid, CivilDate.Valid, daysInMonth_february, isLeapYear]

private theorem commonYear : ¬(CivilDate.mk 1901 2 29).Valid := by
  simp [CivilDate.Valid, daysInMonth_february, isLeapYear]

example : encode? ⟨⟨0, 2, 29⟩, -1⟩ = none := by decide +kernel
example : encode? ⟨⟨0, 2, 29⟩, 86400⟩ = none := by decide +kernel

-- Even when the input aliases both outputs, a rejected call leaves every cell alone.
example (m : Nat → Int) :
    split ⟨0, 0, 0⟩ (⟨1901, 2, 29⟩, m) = (false, m) :=
  split_invalid _ _ _ (fun h => commonYear h.1)

private def run (remainder : Nat) :=
  split ⟨0, 0, remainder⟩ (⟨-4712, 1, 1⟩, fun _ => 43199)

private theorem run_eq (r : Nat) :
    run r = (true, commit (fun _ => 43199) [(0, -1), (r, 86399)]) :=
  split_success ⟨0, 0, r⟩ ⟨-4712, 1, 1⟩ (fun _ => 43199) beforeNoon

example : (run 1).1 ∧ (run 1).2 0 = -1 ∧ (run 1).2 1 = 86399 := by simp [run_eq, commit]
example : (run 0).2 0 = 86399 := by simp [run_eq, commit]
example : (run 0).2 2 = 43199 := by simp [run_eq, commit]

-- Re-encode a clock reply without introducing any further observation.
private def ticks := seqEvents now (record (fun _ _ => []) encode?)

example : ((spec Operation.now).seqEvents
    ((spec Operation.encode).record (fun _ _ => []))).Holds ticks :=
  now_correct.seqEvents (encode_correct.record _)

example (s : Int) : ticks s = ([.clock s], some (epoch + s)) := by
  simp [ticks, seqEvents, now, record, fromUnix]

-- Two independently supplied replies are retained in order, even if the clock goes back.
example (s t : Int) : (seqEvents now (fun _ => now t) s).1 = [.clock s, .clock t] := rfl

-- The caller's input does not have to be distinct from either output.
example (p q : Split Nat) :
    (((spec Operation.encode).resource p).seq
      ((spec Operation.encode).resource q) (fun date _ => date)).Frames (fun m k => m k) :=
  Silmaril.Semantics.Resource.Contract.seq_frames
    (Spec.resource_frames p _) (Spec.resource_frames q _)

-- The executable client's three cells, for all replies and initial stores.
example (s : Int) (m : Nat → Int) :
    let r := nowInto ⟨some 2⟩ (s, m)
    let input := commit r.2 [(0, r.1.2.second)]
    let out := split ⟨0, 0, 1⟩ (r.1.2.date, input)
    r.1.1 = [.clock s] ∧ out.1 = true ∧ out.2 2 = s ∧
      out.2 0 * 86400 + out.2 1 = epoch + s := by
  let x := fromUnix s
  let n := commit (nowInto ⟨some 2⟩ (s, m)).2 [(0, x.second)]
  let p : Split Nat := ⟨0, 0, 1⟩
  have h : encode? ⟨x.date, n p.input⟩ = some (epoch + s) := (fromUnix_correct s trivial).2
  have saved : (split p (x.date, n)).2 2 = s := by
    rw [split_frame p _ _ (by decide) (by decide)]
    simp [n, commit, nowInto_cell]
  exact ⟨rfl, congrArg Prod.fst (split_success p _ n h), saved,
    (split_reconstruct p _ n h (by decide)).2.2⟩

-- Pure composition retains the second call's admission test.
private def validInput : Spec Stamp Int :=
  ⟨Stamp.Valid, fun x t => encode? x = some t⟩

example (s : Int) : ((spec Operation.fromUnix).seq validInput).pre s :=
  ⟨trivial, fun _ h => h.1⟩
