module

public import Silmaril.Formats.Sqlite.DateTime.Effects.Interaction.Defs

/-! # SQLite 3.54.1 datetime effects
See `docs/projects/databases/sqlite-datetime-effects.md` for the pin and the C profile. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.DateTime.Effects

inductive Purity where
  | ordinary
  | checkConstraint
  | generatedColumn
  | index
  deriving DecidableEq, Repr

/-- The successful transition continues parsing. Rejection leaves the scalar
result SQL NULL, while a result error has already been set in the C context. -/
inductive Transition where
  | next (state : DateState)
  | reject
  | error (error : SqlError)
  deriving DecidableEq

def Transition.eval (finish : DateState → EvalResult) : Transition → EvalResult
  | .next state => finish state
  | .reject => .value .null
  | .error err => .sqlError err

def Purity.check (purity : Purity) (registeredName : String) : Option SqlError :=
  let context := match purity with
    | .ordinary => none
    | .checkConstraint => some "a CHECK constraint"
    | .generatedColumn => some "a generated column"
    | .index => some "an index"
  context.map fun name => .runtime 1 s!"non-deterministic use of {registeredName}() in {name}"

structure VfsClock where
  version : Int
  hasCurrentTimeInt64 : Bool
  deriving DecidableEq, Repr

def VfsClock.usesInt64 (vfs : VfsClock) : Bool :=
  vfs.version ≥ 2 && vfs.hasCurrentTimeInt64

/-- `sqlite3RealToI64` after the legacy VFS binary64 multiplication.
The cast truncates in the signed interval and saturates at its ends. -/
def legacyMilliseconds (day : LegacyDay) : IJD :=
  let scaled := day.val * Float.Model.ofNat 86400000
  let limit := Float.Model.ofNat 9223372036854774784
  if scaled < -limit then -9223372036854775808
  else if scaled > limit then 9223372036854775807
  else scaled.toInt64.toInt

def sampleClock (vfs : VfsClock) : Interaction IJD :=
  if vfs.usesInt64 then
    .ask .currentTimeInt64 fun
      | .ok time => .done time.toInt
      | .error .. => .done 0
  else
    .ask .currentTime fun
      | .ok day => .done (legacyMilliseconds day)
      | .error .. => .done 0

/-- `iCurrentTime` uses zero as its sentinel. A VDBE execution entry
(e.g. the next row-producing step) starts with `ClockCache.beginStep`. -/
structure ClockCache where
  reading : IJD
  deriving DecidableEq, Repr

def ClockCache.beginStep : ClockCache := ⟨0⟩

/-- With STAT4 and no VDBE, the cache slot is a fresh local for each call. -/
inductive ClockScope where
  | statement
  | stat4WithoutVdbe
  deriving DecidableEq, Repr

def readClock (vfs : VfsClock) (scope : ClockScope) (cache : ClockCache) :
    Interaction (IJD × ClockCache) := do
  match scope with
  | .statement =>
    if cache.reading != 0 then return (cache.reading, cache)
    let reading ← sampleClock vfs
    return (reading, ⟨reading⟩)
  | .stat4WithoutVdbe =>
    let reading ← sampleClock vfs
    return (reading, cache)

/-- The shared transition for explicit or implicit now and leading subsec.
The caller supplies the initial state (including any parsed subsec flag). -/
def setCurrent (purity : Purity) (registeredName : String) (vfs : VfsClock)
    (scope : ClockScope) (cache : ClockCache) (state : DateState) :
    Interaction (Transition × ClockCache) := do
  if let some error := purity.check registeredName then return (.error error, cache)
  let (jd, cache) ← readClock vfs scope cache
  if jd ≤ 0 then return (.reject, cache)
  return (.next { state.clearYMD_HMS_TZ with iJD := some jd, isUtc := true, isLocal := false },
    cache)

inductive LocaltimeBuild where
  | omitted
  | localtimeR
  | localtimeS
  | staticBuffer
  deriving DecidableEq, Repr

/-- The CRT auto-selection condition is the conjunction of `_MSC_VER` and
`_CRT_INSECURE_DEPRECATE`. Explicit `HAVE_LOCALTIME_R` has precedence. -/
def LocaltimeBuild.select (omitted haveR haveS msvcSecureCrt : Bool) : LocaltimeBuild :=
  if omitted then .omitted
  else if haveR then .localtimeR
  else if haveS || msvcSecureCrt then .localtimeS
  else .staticBuffer

inductive LocaltimeFault where
  | off
  | fail
  | alternate
  deriving DecidableEq, Repr

/-- Compile-time settings and test-control dispatch held fixed through the
conversion. The provider can still change its replies between calls. -/
structure LocaltimeProfile where
  build : LocaltimeBuild
  threadsafe : Bool
  untestable : Bool
  fault : LocaltimeFault
  deriving DecidableEq, Repr

def LocaltimeProfile.effectiveFault (profile : LocaltimeProfile) : LocaltimeFault :=
  if profile.untestable then .off else profile.fault

/-- In the static-buffer branch, the native call precedes the optional test
override even when the native result is discarded. Each event records
whether the call is in the static main mutex section. -/
def osLocaltime (profile : LocaltimeProfile) (second : Int) :
    Interaction (Option BrokenDown) := do
  match profile.build with
  | .omitted => return none
  | .staticBuffer =>
    let native ← Interaction.call (.localtime (.staticBuffer profile.threadsafe) second)
    match profile.effectiveFault with
    | .off => return native
    | .fail => return none
    | .alternate => Interaction.call (.localtime (.alternate profile.threadsafe) second)
  | .localtimeR | .localtimeS =>
    match profile.effectiveFault with
    | .off =>
      let entry := if profile.build == .localtimeR then .localtimeR else .localtimeS
      Interaction.call (.localtime entry second)
    | .fail => return none
    | .alternate => Interaction.call (.localtime (.alternate false) second)

/-- Count logical conversions in a trace. In the static-buffer branch the
native lookup and any alternate lookup belong to the same conversion. -/
def localtimeProbeWeight (profile : LocaltimeProfile) : Request → Nat
  | .localtime (.alternate _) _ => if profile.build == .staticBuffer then 0 else 1
  | .localtime _ _ => 1
  | _ => 0

/-- The last direct input iJD is inclusive, with the check made on
milliseconds before the whole-second cast. -/
def lastDirectIJD : IJD := 213014145600000

def directRange (jd : IJD) : Bool := decide (unixEpoch ≤ jd ∧ jd ≤ lastDirectIJD)

structure LocaltimeInput where
  unixSecond : Int
  yearDifference : Int
  deriving DecidableEq, Repr

def equivalentYear (year : Int) : Int := 2000 + year.tmod 4

/-- The C conversion from iJD to `time_t` for signed time_t of at least
32 bits on the modeled range. -/
def localtimeSecond (jd : IJD) : Int := jd.tdiv 1000 - unixEpoch.tdiv 1000

namespace Internal

/-- `computeJD` checks `validJD` before any conversion, and can compute even
when the error flag is set. The error reset's underlying iJD is zero. -/
def computeJD (state : DateState) : DateState :=
  let result := { state with error := none }.computeJD
  if result.error.isSome then result else { result with error := state.error }

def sourceIJD (state : DateState) : IJD := state.iJD.getD 0

/-- Out-of-range YMD resets the C object. The following HMS computation
still runs and computes the default date's midnight in the reset copy. -/
def mappingFields (state : DateState) : DateState :=
  let result := { state with error := none }.computeYMD
  { { result with error := none }.computeHMS with error := result.error.or state.error }

end Internal

/-- Produce the argument and year adjustment used by the actual call.
The input is the state after `computeJD`. The mapped copy preserves cached
YMD/HMS if present. C uses the signed, truncating remainder for the year. -/
def localtimeInput (state : DateState) : LocaltimeInput :=
  let jd := Internal.sourceIJD state
  if directRange jd then ⟨localtimeSecond jd, 0⟩ else
    let fields := Internal.mappingFields state
    let year := fields.ymd.elim 0 (·.year)
    let mapped := equivalentYear year
    let shifted := Internal.computeJD
      { fields with iJD := none, ymd := fields.ymd.map ({ · with year := mapped }) }
    ⟨localtimeSecond (Internal.sourceIJD shifted), mapped - year⟩

/-- Restore the year from the returned civil fields, including a backend
crossing into a different year. Carry the original iJD's milliseconds using
the C binary64 multiplication and addition in source order. -/
def restoreLocaltime (state : DateState) (input : LocaltimeInput) (tm : BrokenDown) :
    DateState :=
  let year := tm.yearSince1900 + 1900 - input.yearDifference
  let ms := (Internal.sourceIJD state).tmod 1000
  let seconds := Float.Model.ofInt tm.second +
    Float.Model.ofInt ms * Float.Model.ofScientific 1 (-3)
  { state with
    iJD := none
    ymd := some ⟨year, tm.monthFromZero + 1, tm.day⟩
    hms := some ⟨tm.hour, tm.minute, seconds⟩
    rawSeconds := none
    tzMinutes := 0
    error := none }

def localtimeUnavailable : SqlError := .runtime 1 "local time unavailable"

/-- `toLocaltime` does the conversion before the modifier sets provenance. -/
def toLocaltime (profile : LocaltimeProfile) (state : DateState) :
    Interaction (Except SqlError DateState) := do
  let state := Internal.computeJD state
  let input := localtimeInput state
  match ← osLocaltime profile input.unixSecond with
  | none => return .error localtimeUnavailable
  | some tm => return .ok (restoreLocaltime state input tm)

inductive ZoneModifier where
  | localtime
  | utc
  deriving DecidableEq, Repr

/-- The original local iJD remains fixed. Each further guess subtracts
the previous error (converted local iJD minus the original). The natural
counts the additional probes after the mandatory first probe. -/
def utcSearch (profile : LocaltimeProfile) (original : IJD) (remaining : Nat)
    (guess : IJD) : Interaction (Except SqlError IJD) := do
    match ← toLocaltime profile { iJD := some guess } with
    | .error error => return .error error
    | .ok localState =>
      let err := Internal.sourceIJD (Internal.computeJD localState) - original
      if err == 0 then return .ok guess
      match remaining with
      | 0 => return .ok guess
      | n + 1 => utcSearch profile original n (guess - err)
termination_by remaining

def zoneStep (profile : LocaltimeProfile) (purity : Purity) (registeredName : String)
    (modifier : ZoneModifier) (state : DateState) : Interaction Transition := do
  if profile.build == .omitted then return .reject
  if let some error := purity.check registeredName then return .error error
  match modifier with
  | .localtime =>
    if state.isLocal then return .next { state with isUtc := false }
    match ← toLocaltime profile state with
    | .error error => return .error error
    | .ok localState => return .next { localState with isUtc := false, isLocal := true }
  | .utc =>
    if state.isUtc then return .next state
    let original := Internal.sourceIJD (Internal.computeJD state)
    match ← utcSearch profile original 3 original with
    | .error error => return .error error
    | .ok guess => return .next { iJD := some guess, isUtc := true }

end Silmaril.Formats.Sqlite.DateTime.Effects
