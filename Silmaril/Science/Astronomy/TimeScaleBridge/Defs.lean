module

public import Silmaril.Numeric.TimeScale.Defs
public import Silmaril.Science.Astronomy.Foundation.Defs

/-! # Astronomy epochs from checked time-scale readings

Each output is measured from numerical JD 2451545.0 on its own scale.
-/

@[expose] public section

namespace Silmaril.Science.Astronomy.TimeScaleBridge

open Silmaril.Numeric

noncomputable section

/-- Apply the conventional TT(TAI) equivalence and re-express its reading as an epoch. -/
def tt (t : TimeScale.TAI) : Epoch .tt :=
  Epoch.ofSecondsSince1970 .tt (TimeScale.taiTTTAI t).seconds

/-- Re-express a supplied UT1 reading as an epoch on UT1. -/
def ut1 (reading : TimeScale.UT1) : Epoch .ut1 :=
  Epoch.ofSecondsSince1970 .ut1 reading.seconds

/-- Look up UT1 for the physical instant and convert the sourced reading to days. -/
def ut1? (data : TimeScale.EarthOrientation) (t : TimeScale.TAI) :
    Option (TimeScale.Sourced (Epoch .ut1)) :=
  (data.ut1? t).map (TimeScale.Sourced.map ut1)

end

end Silmaril.Science.Astronomy.TimeScaleBridge
