module

public import Silmaril.Formats.Sqlite.DateTime.Effects.Defs
public import Silmaril.Formats.Sqlite.DateTime.Pure.Defs

/-! Assemble the pure SQLite datetime stages and the clock and zone effects
in the order in which the scalar implementation observes them. -/

public section

namespace Silmaril.Formats.Sqlite.DateTime.Effects.SQL

open Silmaril.SQLite.Relational (SqlValue)

structure Context where
  limits : Pure.Limits
  purity : Purity
  vfs : VfsClock
  clockScope : ClockScope
  localtime : LocaltimeProfile

private def Context.effectivePurity (context : Context) : Purity :=
  match context.clockScope with
  | .statement => context.purity
  | .stat4WithoutVdbe => .ordinary

private def functionName : Function → String
  | .date => "date"
  | .time => "time"
  | .datetime => "datetime"
  | .julianday => "julianday"
  | .unixepoch => "unixepoch"
  | .strftime => "strftime"
  | .timediff => "timediff"

private abbrev EvalM := ExceptT EvalResult (StateT ClockCache Interaction)

private def stage {α : Type} (result : Pure.Stage α) : EvalM α :=
  match result with
  | .ok value => pure value
  | .error .null => throw (.value .null)
  | .error (.unsupported reason) => throw (.unsupported reason)

private def effect {α : Type} (program : Interaction α) : EvalM α :=
  liftM (liftM program : StateT ClockCache Interaction α)

private def step (transition : Transition) : EvalM DateState :=
  match transition with
  | .next state => pure state
  | .reject => throw (.value .null)
  | .error err => throw (.sqlError err)

private def clock (context : Context) (name : String) (request : Pure.CurrentTime) :
    EvalM DateState := do
  let cache ← get
  let (transition, nextCache) ← effect
    (setCurrent context.effectivePurity name context.vfs context.clockScope cache
      { useSubsec := request == .subsec })
  set nextCache
  step transition

private def zone (context : Context) (name : String) (modifier : Pure.ZoneModifier)
    (state : DateState) : EvalM DateState := do
  let operation : ZoneModifier := match modifier with
    | .localtime => .localtime
    | .utc => .utc
  step (← effect (zoneStep context.localtime context.effectivePurity name operation state))

private def evalDateArgs (context : Context) (name : String) (args : List SqlValue) :
    EvalM DateState := do
  let initial ← stage (Pure.parseInitial args.head?)
  let mut state ← match initial with
    | .state value => pure value
    | .current request => clock context name request
  -- The early argc=0 return in isDate skips final iJD validation.
  if args.isEmpty then return state
  let mut index := 1
  for modifier in args.drop 1 do
    state ← match ← stage (Pure.applyModifier index modifier state) with
      | .state next => pure next
      | .zone operation input => zone context name operation input
    index := index + 1
  stage (Pure.finish args.length state)

private def output (limits : Pure.Limits) (function : Function) (format : ByteArray)
    (state : DateState) : EvalResult :=
  if state.iJD.any (fun jd => !validIJD jd) then
    -- An out-of-range positive sample can reach this point only through the
    -- omitted time-value path. C's YMD reset leaves zero civil fields.
    match function with
    | .date | .datetime => Pure.output limits function format
        { ymd := some ⟨0, 0, 0⟩, hms := some ⟨0, 0, Float.Model.ofNat 0⟩ }
    | .strftime => .unsupported .currentTime
    | _ => Pure.output limits function format state
  else Pure.output limits function format state

private def evalRegistered (context : Context) (function : Function) (name : String)
    (args : List SqlValue) : EvalM EvalResult := do
  match function, args with
  | .strftime, [] => return .value .null
  | .strftime, format :: args =>
    let some format := Pure.materializeText format | return .value .null
    return output context.limits .strftime format (← evalDateArgs context name args)
  | .timediff, [target, source] =>
    let target ← evalDateArgs context name [target]
    let source ← evalDateArgs context name [source]
    return Pure.outputDifference context.limits target source
  | _, _ =>
    return output context.limits function ByteArray.empty (← evalDateArgs context name args)

private def run (program : EvalM EvalResult) (cache : ClockCache) :
    Interaction (EvalResult × ClockCache) := do
  let (result, cache) ← program.run cache
  return ((match result with | .ok value | .error value => value), cache)

/-- An admitted scalar call shares its updated clock cache with the next call
in the same VDBE execution. Use `ClockCache.beginStep` at execution entry. -/
def eval (context : Context) (cache : ClockCache) (function : Function)
    (args : List SqlValue) : Interaction (EvalResult × ClockCache) :=
  match Pure.admit context.limits function args.length with
  | .error _ => .done (.sqlError (.wrongArity function args.length), cache)
  | .ok () => run (evalRegistered context function (functionName function) args) cache

/-- The three bare SQL current-time registrations in a full datetime build. -/
inductive CurrentKeyword where
  | currentDate
  | currentTime
  | currentTimestamp
  deriving DecidableEq, Repr

def evalCurrentKeyword (context : Context) (cache : ClockCache) (keyword : CurrentKeyword) :
    Interaction (EvalResult × ClockCache) :=
  let (function, name) : Function × String := match keyword with
    | .currentDate => (.date, "current_date")
    | .currentTime => (.time, "current_time")
    | .currentTimestamp => (.datetime, "current_timestamp")
  run (evalRegistered context function name []) cache

end Silmaril.Formats.Sqlite.DateTime.Effects.SQL
