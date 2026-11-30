module

public import Silmaril.Formats.Sqlite.DateTime.Pure.Difference

/-! Pure SQLite 3.54.1 date/time SQL calls and the stages used by a caller
that supplies a statement clock and local-time operations. -/

public section

namespace Silmaril.Formats.Sqlite.DateTime.Pure

open Silmaril.SQLite.Relational (SqlValue)

inductive AdmissionError where
  | tooManyArguments (function : Function) (actual : Nat)
  | wrongArity (function : Function) (actual : Nat)
  deriving DecidableEq, Repr

/-- SQL resolution checks the connection's function-argument limit before
it checks the arity of the registered function. -/
@[expose] def admit (limits : Limits) (function : Function) (argc : Nat) :
    Except AdmissionError Unit :=
  if argc > min 1000 limits.functionArgs then .error (.tooManyArguments function argc)
  else if !function.acceptsArity argc then .error (.wrongArity function argc)
  else .ok ()

private def AdmissionError.toSqlError : AdmissionError → SqlError
  | .tooManyArguments f argc | .wrongArity f argc => .wrongArity f argc

private def StageError.toResult : StageError → EvalResult
  | .null => .value .null
  | .unsupported reason => .unsupported reason

/-- Evaluate only the date arguments, with the time-value first and the
modifiers in SQL order. The pure call leaves host requests unsupported. -/
def evalDateArgs (args : List SqlValue) : Stage DateState := do
  let .state state ← parseInitial args.head? | throw (.unsupported .currentTime)
  let mut state := state
  let mut index := 1
  for modifier in args.drop 1 do
    let .state next ← applyModifier index modifier state | throw (.unsupported .modifiers)
    state := next
    index := index + 1
  finish args.length state

private def run (limits : Limits) (function : Function) (args : List SqlValue) : Stage EvalResult := do
  match function, args with
  | .strftime, [] => return .value .null
  | .strftime, format :: args =>
    let some format := materializeText format | throw .null
    return output limits .strftime format (← evalDateArgs args)
  | .timediff, [target, source] =>
    let target ← evalDateArgs [target]
    let source ← evalDateArgs [source]
    return outputDifference limits target source
  | _, _ => return output limits function ByteArray.empty (← evalDateArgs args)

private def inputTooBig (limits : Limits) (value : SqlValue) : Bool :=
  match value with
  | .text _ | .blob _ => (materializeText value).any (·.size > limits.effectiveLength)
  | _ => false

/-- Evaluate a bound SQL scalar call on the UTF-8 connection profile.
The load of bound values can hit the length limit before scalar dispatch.
Clock, zone and undefined C operations have explicit unsupported results. -/
def eval (limits : Limits) (function : Function) (args : List SqlValue) : EvalResult :=
  match admit limits function args.length with
  | .error err => .sqlError err.toSqlError
  | .ok () =>
    if args.any (inputTooBig limits) then tooBig else
      match run limits function args with
      | .error err => err.toResult
      | .ok result => result

end Silmaril.Formats.Sqlite.DateTime.Pure
