module

public import Silmaril.Numeric.Julian.Defs
public import Silmaril.Numeric.Gregorian.DateConversionReferences.Defs
public import Silmaril.Semantics.CallSpec.Defs

/-! # Exact whole-second Julian Dates, civil labels and a clock boundary -/

@[expose] public section

namespace Silmaril.Numeric.JulianDate

open Semantics.CallSpec
open Gregorian.DateConversionReferences.Boost (unixJulianDay)

/-- An integer tick is 1/86400 day. The Unix epoch is JD 2440587.5. -/
def epoch : Int := unixJulianDay * 86400 - 43200

/-- A proleptic Julian label and seconds since civil midnight. -/
structure Stamp where
  date : Julian.CivilDate
  second : Int
  deriving Repr, DecidableEq

/-- All astronomical years, calendar-valid fields and a uniform 86400-second day. -/
def Stamp.Valid (x : Stamp) : Prop :=
  x.date.Valid ∧ 0 ≤ x.second ∧ x.second < 86400

instance (x : Stamp) : Decidable x.Valid := inferInstanceAs
  (Decidable (x.date.Valid ∧ 0 ≤ x.second ∧ x.second < 86400))

/-- Checked conversion to ticks since Julian noon on astronomical −4712-01-01. -/
def encode? (x : Stamp) : Option Int :=
  if 0 ≤ x.second ∧ x.second < 86400 then
    x.date.toEpochDay?.map (fun d => epoch + d * 86400 + x.second)
  else none

/-- Euclidean division handles times before the epoch and before JD zero. -/
def decode (ticks : Int) : Stamp :=
  let elapsed := ticks - epoch
  ⟨Julian.CivilDate.ofEpochDay (elapsed / 86400), elapsed % 86400⟩

/-- Signed seconds relative to Gregorian 1970-01-01 at midnight. -/
def fromUnix (seconds : Int) : Stamp := decode (epoch + seconds)

inductive Event where
  | clock (seconds : Int)
  deriving Repr, DecidableEq

/-- The environment supplies one reply. No host clock is read. -/
def now : Int → List Event × Stamp :=
  record (fun seconds _ => [.clock seconds]) fromUnix

/-- Keys for three views of the same calendar. -/
inductive Operation where
  | encode
  | fromUnix
  | now

/-- The specification fixes rejection and characterizes success by the inverse. -/
instance : HasSpec Operation.encode Stamp (Option Int) where
  spec.pre _ := True
  spec.post x result := (result = none ↔ ¬x.Valid) ∧
    ∀ t, result = some t ↔ decode t = x

instance : HasSpec Operation.fromUnix Int Stamp where
  spec.pre _ := True
  spec.post seconds x := x.Valid ∧ encode? x = some (epoch + seconds)

instance : HasSpec Operation.now Int (List Event × Stamp) where
  spec := (spec Operation.fromUnix).record (fun seconds _ => [.clock seconds])

/-- Read seconds from one cell. Write the floor of JD and its remainder
in seconds to two cells in that order. Return false without writing on rejection. -/
structure Split (L : Type _) where
  input : L
  day : L
  remainder : L

instance {L : Type _} (p : Split L) :
    OutParams p Julian.CivilDate L Int Stamp (Option Int) Bool where
  read date m := ⟨date, m p.input⟩
  writes _ result := match result with
    | none => []
    | some t => [(p.day, t / 86400), (p.remainder, t % 86400)]
  result := Option.isSome

def split {L : Type _} [DecidableEq L] (p : Split L) :
    Julian.CivilDate × Store L Int → Bool × Store L Int :=
  runOut p encode?

/-- Optionally save the raw clock reply while returning the observed civil time. -/
structure ClockOutput (L : Type _) where
  dest : Option L

instance {L : Type _} (p : ClockOutput L) :
    OutParams p Int L Int Int (List Event × Stamp) (List Event × Stamp) where
  read seconds _ := seconds
  writes seconds _ := p.dest.toList.map fun k => (k, seconds)
  result := id

def nowInto {L : Type _} [DecidableEq L] (p : ClockOutput L) :
    Int × Store L Int → (List Event × Stamp) × Store L Int :=
  runOut p now

end Silmaril.Numeric.JulianDate
