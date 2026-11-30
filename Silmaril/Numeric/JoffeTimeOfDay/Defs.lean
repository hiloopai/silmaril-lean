module

/-! Unsigned time-of-day arithmetic from fast-world-calendars
(commit 41eb0be7a1a73cea512241c0a3a776ffe72bf720) and the pinned originals.
The models use natural-number division for unsigned right shifts and remainders
for low-word casts and masks. Thms gives the bounds under which they model the
source results. -/

@[expose] public section

namespace Silmaril.Numeric.JoffeTimeOfDay

structure HMS where
  hour : Nat
  minute : Nat
  second : Nat
  deriving DecidableEq, Repr

/-- An elapsed duration in whole seconds. Only the minute and second wrap. -/
def elapsed (t : Nat) : HMS :=
  ⟨t / 3600, t / 60 % 60, t % 60⟩

def traditional1 (t : Nat) : HMS :=
  let withinHour := t % 3600
  ⟨t / 3600, withinHour / 60, withinHour % 60⟩

def traditional2 (t : Nat) : HMS :=
  ⟨t / 3600, (t / 60) % 60, t % 60⟩

def traditional3 (t : Nat) : HMS :=
  let totalMinutes := t / 60
  ⟨totalMinutes / 60, totalMinutes % 60, t % 60⟩

def traditional1FP (t : Nat) : HMS :=
  let hour := t * 1193047 / 2^32
  let withinHour := t - hour * 3600
  let minute := withinHour * 71582789 / 2^32
  ⟨hour, minute, withinHour - minute * 60⟩

def neri (t : Nat) : HMS :=
  let product := t * 71582789
  let totalMinutes := product / 2^32
  let minutesProduct := totalMinutes * 71582789
  ⟨minutesProduct / 2^32, minutesProduct % 2^32 / 71582789,
    product % 2^32 / 71582789⟩

def neriFP (t : Nat) : HMS :=
  let product := t * 71582789
  let totalMinutes := product / 2^32
  let minutesProduct := totalMinutes * 71582789
  ⟨minutesProduct / 2^32, minutesProduct % 2^32 * 4026531799 / 2^58,
    product % 2^32 * 4026531799 / 2^58⟩

/-- Neri–Schneider's original benchmark divides by 3600 first. -/
def neriOriginal (t : Nat) : HMS :=
  let product := t * 1193047
  let rest := product % 2^32 / 1193047
  let restProduct := rest * 71582789
  ⟨product / 2^32, restProduct / 2^32, restProduct % 2^32 / 71582789⟩

def subtractFields (t totalMinutes hour : Nat) : HMS :=
  ⟨hour, totalMinutes - hour * 60, t - totalMinutes * 60⟩

def v1 (t : Nat) : HMS :=
  subtractFields t (t / 60) (t / 3600)

def v1FP (t : Nat) : HMS :=
  subtractFields t (t * 71582789 / 2^32) (t * 1193047 / 2^32)

def v2 (t : Nat) : HMS :=
  let hoursProduct := t * 1193047
  ⟨hoursProduct / 2^32, hoursProduct % 2^32 * 60 / 2^32,
    (t * 71582789) % 2^32 * 60 / 2^32⟩

/-- The source still accepts a UInt32 input. The two reciprocals are scaled by 2^32. -/
def v2Wide (t : Nat) : HMS :=
  let hoursProduct := t * (1193047 * 2^32)
  let minutesLow := (t * (71582789 * 2^32)) % 2^64
  ⟨hoursProduct / 2^64, hoursProduct % 2^64 * 60 / 2^64, minutesLow * 60 / 2^64⟩

def paddedFields (t totalMinutes hour : Nat) : HMS :=
  ⟨hour, (totalMinutes + 4 * hour) % 64, (t + 4 * totalMinutes) % 64⟩

def v3 (t : Nat) : HMS :=
  paddedFields t (t * 71582789 / 2^32) (t * 1193047 / 2^32)

def v3b (t : Nat) : HMS :=
  let hoursProduct := t * 1193047
  let minutesLow := (t * 71582789) % 2^32
  ⟨hoursProduct / 2^32, hoursProduct % 2^32 * 60 / 2^32,
    minutesLow / 2^26 - minutesLow / 2^30⟩

def v3c (t : Nat) : HMS :=
  let minutesProduct := t * 71582789
  let hour := t * 1193047 / 2^32
  let minutesLow := minutesProduct % 2^32
  ⟨hour, (minutesProduct / 2^32 + 4 * hour) % 64,
    minutesLow / 2^26 - minutesLow / 2^30⟩

def v3Wide (t : Nat) : HMS :=
  paddedFields t (t * (71582789 * 2^32) / 2^64) (t * (1193047 * 2^32) / 2^64)

def v3WideB (t : Nat) : HMS :=
  let minutesProduct := t * (71582789 * 2^32)
  let hour := t * (1193047 * 2^32) / 2^64
  let minutesLow := minutesProduct % 2^64
  ⟨hour, (minutesProduct / 2^64 + 4 * hour) % 64,
    minutesLow / 2^58 - minutesLow / 2^62⟩

/-- Scalar V4, with UInt32 products before each shift. -/
def v4 (t : Nat) : HMS :=
  let hour := (t * 37283) % 2^32 / 2^27
  let rest := t - hour * 3600
  let minute := (rest * 2185) % 2^32 / 2^17
  ⟨hour, minute, rest - minute * 60⟩

/-- A local clock label with one extra second after 23:59:59. -/
inductive LocalLabel where
  | nominal (fields : HMS)
  | extraSecond
  deriving DecidableEq, Repr

def LocalLabel.fields : LocalLabel → HMS
  | .nominal hms => hms
  | .extraSecond => ⟨23, 59, 60⟩

/-- Local labels are defined on 0–86400 inclusive and carry no date. -/
def localLabel (t : Nat) : Option LocalLabel :=
  if t < 86400 then some (.nominal (elapsed t))
  else if t = 86400 then some .extraSecond
  else none

def leap0 (t : Nat) : HMS :=
  let extra := if t = 86400 then 1 else 0
  let hms := v2 (t - extra)
  { hms with second := hms.second + extra }

def leap1 (t : Nat) : HMS :=
  subtractFields t ((t + 1) * 143163919 / 2^33) ((t + 1) * 2386065 / 2^33)

def leap2 (t : Nat) : HMS :=
  subtractFields t ((t * 71582788 + 0x59F0) / 2^32) ((t * 1193046 + 0x9C00) / 2^32)

structure Subsecond where
  hms : HMS
  fraction : Nat
  deriving DecidableEq, Repr

/-- The scale counts input ticks per second. -/
def elapsedSubsecond (scale t : Nat) : Subsecond :=
  ⟨elapsed (t / scale), t % scale⟩

def ms1 (t : Nat) : Subsecond :=
  ⟨v3 (t / 1000), t % 1000⟩

def ms2 (t : Nat) : Subsecond :=
  let seconds := t * 274877907 / 2^38
  let minutes := t * 1172812403 / 2^46
  let hours := t * 2501999793 / 2^53
  ⟨subtractFields seconds minutes hours, t - seconds * 1000⟩

def ns1 (t : Nat) : Subsecond :=
  ⟨v2 (t / 1000000000 % 2^32), t % 1000000000⟩

/-- UInt32 subtraction, including narrowing of its operands. -/
def sub32 (x y : Nat) : Nat :=
  (x % 2^32 + 2^32 - y % 2^32) % 2^32

/-- The product wraps in UInt32, the subtraction in UInt64, and the result narrows to UInt32.
The equivalent low-word subtraction uses a single UInt32 residue. -/
def nanoResidue (t seconds : Nat) : Nat :=
  sub32 t (seconds * 1000000000)

def ns2 (t : Nat) : Subsecond :=
  let seconds := t / 1000000000 % 2^32
  let minutes := t / 60000000000 % 2^32
  let hours := t / 3600000000000 % 2^32
  ⟨⟨hours, sub32 minutes (hours * 60), sub32 seconds (minutes * 60)⟩,
    nanoResidue t seconds⟩

def ns3 (t : Nat) : Subsecond :=
  let seconds := (t / 2^9 * 9444732965740 / 2^64) % 2^32
  let minutes := (t / 2^11 * 629648864383 / 2^64) % 2^32
  let hours := (t / 2^13 * 41976590959 / 2^64) % 2^32
  ⟨⟨hours, sub32 minutes (hours * 60), sub32 seconds (minutes * 60)⟩,
    nanoResidue t seconds⟩

def ns4 (t : Nat) : Subsecond :=
  let seconds := t / 2^9 * 9444732965740 / 2^64
  ⟨v2 seconds, t - seconds * 1000000000⟩

def ns5 (t : Nat) : Subsecond :=
  let input := t / 2^9
  let seconds := (input * 2199 + input * 99881871 / 2^32) / 2^32
  ⟨v2 seconds, t - seconds * 1000000000⟩

def ns6 (t : Nat) : Subsecond :=
  let input := t / 2^9
  let seconds := (input * 36028797 + input * 39 / 2^11) / 2^46
  ⟨v2 seconds, t - seconds * 1000000000⟩

def consroe1 (t : Nat) : HMS :=
  let product := t * (1193047 * 2^32 + 559241)
  paddedFields t (product % 2^64 / 2^25) (product / 2^64)

def consroe2 (t : Nat) : HMS :=
  let product := t * (2386093 * 2^42 + 71582789)
  paddedFields t (product % 2^64 / 2^32) (product / 2^64 / 2^11)

def consroeOriginal1 (t : Nat) : HMS :=
  let product := t * 0x0012345700111112
  paddedFields t (product % 2^64 / 2^26 % 2^32) (product / 2^64)

def consroeOriginal2 (t : Nat) : HMS :=
  let product := t * 0x91a2b49800444445
  paddedFields t (product % 2^64 / 2^28 % 2^32) (product / 2^64 / 2^11)

end Silmaril.Numeric.JoffeTimeOfDay
