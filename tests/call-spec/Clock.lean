module

import Silmaril.Numeric.JulianDate.Defs
meta import Silmaril.Numeric.JulianDate.Defs

/-! Replay one signed Unix second, then split the Julian Date in place. -/

open Silmaril.Numeric.JulianDate

public def main (args : List String) : IO UInt32 := do
  let [arg] := args | throw (IO.userError "Expected one signed Unix second")
  let some s := arg.toInt? | throw (IO.userError "Invalid integer")
  let ((events, x), m) := nowInto (⟨some 2⟩ : ClockOutput Nat) (s, fun _ => 0)
  let input := Silmaril.Semantics.CallSpec.commit m [(0, x.second)]
  let (ok, out) := split ⟨0, 0, 1⟩ (x.date, input)
  unless ok && out 2 == s && out 0 * 86400 + out 1 == epoch + s do
    throw (IO.userError "Clock replay or split failed")
  IO.println s!"{repr events}"
  IO.println s!"Julian {x.date.year}-{x.date.month}-{x.date.day}, second {x.second} since midnight"
  IO.println s!"JD {out 0} + {out 1}/86400"
  return 0
