# SQLite 3.54.1 pure datetime

The executable API is [Pure/Defs.lean](../../Silmaril/Formats/Sqlite/DateTime/Pure/Defs.lean).
It takes the existing SQLite storage values and uses the fixed datetime core's civil
parser, calendar arithmetic and cache transitions.
[Core](sqlite-datetime-core.md) · [Coverage baseline](sqlite-datetime.md) ·
[SQLite Fossil source](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76) ·
[SQLite Git source](https://github.com/sqlite/sqlite/tree/57520227c95396ce39ba6ecaac8d475b78dd3964)

## Effects interface

The signatures below are in `Silmaril.Formats.Sqlite.DateTime.Pure`. `Stage α` is
`Except StageError α`, where `.null` yields SQL NULL and `.unsupported reason` records
an operation outside the modeled domain.

```lean
admit (limits : Limits) (function : Function) (argc : Nat) : Except AdmissionError Unit
materializeText (value : SqlValue) : Option ByteArray
parseInitial (arg : Option SqlValue) : Stage Initial
supplyCurrent (request : CurrentTime) (reply : Option IJD) : Stage DateState
applyModifier (index : Nat) (value : SqlValue) (state : DateState) : Stage ModifierStep
finish (argc : Nat) (state : DateState) : Stage DateState
output (limits : Limits) (function : Function) (format : ByteArray) (state : DateState) : EvalResult
outputDifference (limits : Limits) (target source : DateState) : EvalResult
eval (limits : Limits) (function : Function) (args : List SqlValue) : EvalResult
```

Resolve arity first. For `strftime`, return NULL if the format is missing or
materializes to NULL, then evaluate the time-value and modifiers. For each input,
`parseInitial` yields `.state state` or `.current request`, with distinct requests
`.omitted`, `.now` and `.subsec`. Check purity before obtaining a clock reply and pass
that reply to `supplyCurrent`. Omission takes SQLite's early return and bypasses
`finish`. An explicit time-value goes through each one-based modifier and then
`finish`, which counts the time-value and its modifiers. For `.zone operation state`
from `applyModifier`, check purity before examining provenance. Resume at the
following modifier with the returned state. For `timediff`, finish the two input
values separately, target first, before calling `outputDifference`.

`admit` distinguishes an excessive argument count from wrong registered arity.
`eval` projects both to the core's prepare-error constructor `.wrongArity`.
Consumers that compare prepare diagnostics can use `admit` directly.

The profile models the direct-amalgamation Linux x86-64 build in the baseline, with
the default length and function-argument limits and 17-digit alternate-form REAL
stringification. The SQL carrier holds logical storage values after binding. Pointer
objects can project through `Value.toSql`, and NaN maps to NULL through
`SqlValue.ofRealBits`. UTF-16 translation assumes `SQLITE_REPLACE_INVALID_UTF` is
disabled. UTF-8 and BLOB input retain bytes through the first NUL seen by the datetime
parser. Format literals preserve the original bytes.

SQLite output limits include the terminating byte and printf scratch reservation
during `strftime` buffer growth. The capacity model uses the 8-byte rounding of
SQLite's size-tracking allocator in the direct-amalgamation build. Other allocator
profiles and allocation failure are outside this model. Host time, VDBE context,
local-time oracle replies, and binding transformations such as a UTF-16 BOM are
adapter responsibilities. The pure evaluator reports clock and zone delegation as
unsupported when reached. Source float-to-int casts of NaN during civil fraction
computation are also outside the modeled domain.
