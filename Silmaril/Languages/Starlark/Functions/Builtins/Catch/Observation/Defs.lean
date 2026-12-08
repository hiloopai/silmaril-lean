module

public import Silmaril.Languages.Starlark.Functions.Builtins.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Extremum.Keyword.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.SequenceAssignment.Defs
public import Silmaril.Languages.Starlark.Frontend.Identifier.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Catch

open Lists
open Lists.Iteration (restoreIterators)

/-- The pinned spelling rule specialized to the sole candidate `fn`. For a
folded word of length two, distance must be zero. For length three it must
be one (one extra byte); earlier/later lengths cannot beat the threshold.
Only ASCII can contribute `f`, `n` or a single extra byte after folding. -/
def suggestsFn (name : String) : Bool :=
  match (name.toList.filter (· != '_')).map Char.toLower with
  | ['f', 'n'] => true
  | [a, b, c] => a.toNat < 128 && b.toNat < 128 && c.toNat < 128 &&
    ((a == 'f' && b == 'n') || (a == 'f' && c == 'n') || (b == 'f' && c == 'n'))
  | _ => false

/-- The pinned Go `LOCAL`, `LOCALCELL`, and `FREE` reads all use the
binding's source spelling, without quoting. Internal slot names are not
source identifiers; global and unsupported name spellings stay unprojected. -/
def localReadMessage (name : String) : Array UInt8 :=
  s!"local variable {name} referenced before assignment".toUTF8.data

/-- A deliberately partial `EvalError.Error()` projection. Constructors that
lose the source value kind (e.g. generic index-range faults), implementation
limits, and rejected or unsupported operations must not become messages. -/
def errorBytes? : Error → Option (Array UInt8)
  | .explicitFail bytes => some bytes
  | .unpackArity want got => SequenceAssignment.arityBytes? want got
  | .unpackTarget value => SequenceAssignment.targetBytes? value
  | .uninitialized ⟨.local, name⟩ =>
    if Frontend.isAsciiIdentifierWith .pinnedGo name then some (localReadMessage name) else none
  | .scalarOperation (.zeroDivisor .floorDiv) => some "floored division by zero".toUTF8.data
  | .stringSplitLinesKeepEndsType value =>
    some s!"splitlines: for parameter 1: got {typeName value}, want bool".toUTF8.data
  | .catchMissing => some "catch: missing argument for fn".toUTF8.data
  | .catchDuplicate => some "catch: got multiple values for keyword argument \"fn\"".toUTF8.data
  | .catchKeyword name => some ("catch: unexpected keyword argument ".toUTF8.data ++
      (quoteStringBytes name.toUTF8).toArray ++
      (if suggestsFn name then " (did you mean fn?)" else "").toUTF8.data)
  | .catchType keyword value =>
    let label := if keyword then "\"fn\"" else "fn"
    some s!"catch: for parameter {label}: got {typeName value}, want callable".toUTF8.data
  | .builtinArity (.host .catchError) 1 1 supplied =>
    some s!"catch: got {supplied} arguments, want at most 1".toUTF8.data
  | .builtinArity (.host .report) 1 1 supplied =>
    some s!"error: got {supplied} arguments, want 1".toUTF8.data
  | .builtinArity (.host .makeModule) 1 1 supplied =>
    some s!"module: got {supplied} arguments, want 1".toUTF8.data
  | .builtinType (.host .makeModule) value =>
    some s!"module: for parameter 1: got {typeName value}, want string".toUTF8.data
  | .builtinArity (.host (.makeObject kind)) 0 0 (_ + 1)
  | .builtinKeyword (.host (.makeObject kind)) _ =>
    some s!"{kind.name}: unexpected arguments".toUTF8.data
  | .missingEmptyHostField kind name => some s!"{kind.name} has no .{name} field or method".toUTF8.data
  | .fieldStoreReceiver field receiverType => some s!"can't assign to .{field} field of {receiverType}".toUTF8.data
  | .fieldStoreFrozen kind => some s!"cannot set field on a frozen {kind.name}".toUTF8.data
  | .fieldStoreName name suggestion =>
    let suffix := suggestion.elim "" fun candidate => s!" (did you mean .{candidate}?)"
    some s!"no .{name} field{suffix}".toUTF8.data
  | .freezeKeywords => some "freeze does not accept keyword arguments".toUTF8.data
  | .builtinArity (.host .freeze) 1 1 supplied =>
    some s!"freeze got {supplied} arguments, wants 1".toUTF8.data
  | .bytesElementRange index value =>
    some s!"bytes: at index {index}, {value} out of range (want value in unsigned 8-bit range)".toUTF8.data
  | .bytesElementType index value => some s!"bytes: at index {index}, got {typeName value}, want int".toUTF8.data
  | .builtinType .bytesConvert value =>
    match value with
    | .scalar _ | .function _ | .builtin _ =>
      some s!"bytes: got {typeName value}, want string, bytes, or iterable of ints".toUTF8.data
    | _ => none
  | .bytesMembershipNeedle value =>
    some s!"'in bytes' requires bytes or int as left operand, not {typeName value}".toUTF8.data
  | .bytesMembershipRange value =>
    some s!"int in bytes: {value} out of range (want value in unsigned 8-bit range)".toUTF8.data
  | .ordBytesLength bytes => some s!"ord: bytes has length {bytes}, want 1".toUTF8.data
  | .extremumUnexpectedKeyword kind name => ExtremumKeyword.display kind name
  | .namedMissingArguments name [parameter] =>
    some s!"function {name} missing 1 argument ({parameter})".toUTF8.data
  | .namedMissingArguments name (first :: second :: rest) =>
    let parameters := first :: second :: rest
    some s!"function {name} missing {parameters.length} arguments ({String.intercalate ", " parameters})".toUTF8.data
  | .namedDuplicateArgument name parameter =>
    some (s!"function {name} got multiple values for parameter ".toUTF8.data ++
      (quoteStringBytes parameter.toUTF8).toArray)
  | .frozenListAppend _ => some "append: cannot append to frozen list".toUTF8.data
  | .frozenListIndex _ => some "cannot assign to element of frozen list".toUTF8.data
  | .bytesAssignmentTarget => some "bytes value does not support item assignment".toUTF8.data
  | .bytesIndexRange i 0 => some s!"index {i} out of range: empty bytes".toUTF8.data
  | .bytesIndexRange i (last + 1) =>
    some s!"bytes index {i} out of range [{-(Int.ofNat (last + 1))}:{last}]".toUTF8.data
  | .bytesTextAdd .bytesLeft => some "unknown binary op: bytes + string".toUTF8.data
  | .bytesTextAdd .bytesRight => some "unknown binary op: string + bytes".toUTF8.data
  | _ => none

/-- Do not catch implementation faults or fabricate their text. For a real
message, report its original bytes, not a traceback or string representation. -/
def finishWith (observe : Error → Option (Array UInt8)) : Outcome Lists.Value → Outcome Lists.Value
  | .ok _ state => .ok (.scalar .none) state
  | .error err state =>
    match observe err with
    | none => .error err state
    | some bytes =>
      if bytes.size ≤ sequenceSizeLimit then .ok (Lists.Value.ofStringBytes bytes) state
      else .error (.sequenceSizeLimit bytes.size) state

abbrev finish := finishWith errorBytes?

/-- A validated zero-argument call runs on the same reached state. The call
boundary retires its guards and retains the heap and report observation. -/
def runWith (observe : State → Error → Option (Array UInt8))
    (callback : Lists.Value → Meaning Lists.Value) (actual : Actual) : Meaning Lists.Value := fun state =>
  match unpack actual with
  | .error err => .error err state
  | .ok fn => finishWith (observe state) (restoreIterators state.iterators (callback fn state))

abbrev run := runWith (fun _ => errorBytes?)

end Silmaril.Languages.Starlark.Functions.Builtins.Catch
