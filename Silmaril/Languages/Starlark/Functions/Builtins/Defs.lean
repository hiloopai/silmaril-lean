module

public import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryConstructor.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.IterableRows.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Zip.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Extremum.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.IntConversion.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.BytesConstruction.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringHash.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Ordinal.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Fail.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.FloatConversion.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.FloatEq.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Report.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Print.Native.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Matches.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Freeze.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.ModuleObject.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.HostObject.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Reversed.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.ListSearch.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringAffix.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringElems.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Codepoints.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringSearch.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringCase.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringCaseConversion.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringFormat.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringJoin.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringPartition.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringRemoveAffix.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.BinaryStr.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringReplace.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringSplit.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringSplitLines.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringStrip.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringWhitespace.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Add.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Remove.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Clear.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Pop.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Union.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Intersection.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.SymmetricDifference.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Superset.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Subset.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Update.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor RuneCursor acquireIterator extendList isIterable iterationSource truth)

/-- Carrier-only type labels for the existing diagnostics. Use `typeNameIn`
when the live type of an attribute object is available. -/
def typeName : Lists.Value → String
  | .scalar .none => "NoneType"
  | .scalar (.bool _) => "bool"
  | .scalar (.int _) => "int"
  | .scalar (.float _) => "float"
  | .string _ | .rawString _ => "string"
  | .bytes _ => "bytes"
  | .stringElems _ | .stringElemOrds _ => "string.elems"
  | .bytesElems _ => "bytes.elems"
  | .stringCodepoints _ _ => "string.codepoints"
  | .range _ => "range"
  | .list _ => "list"
  | .tuple _ => "tuple"
  | .dict _ => "dict"
  | .set _ => "set"
  | .function _ => "function"
  | .moduleObj _ => "module"
  | .builtin _ => "builtin_function_or_method"

/-- A live host tag overrides the historical object-carrier label. Preserve
`type`'s ordinary label even on a dangling or wrong-kind module reference. -/
def typeNameIn (heap : Heap) (value : Lists.Value) : String :=
  match value with
  | .moduleObj address =>
    match heap.objectData address with
    | .ok (.host kind, _) => kind.name
    | _ => typeName value
  | value => typeName value

def typeAt (value : Lists.Value) : Meaning Lists.Value := fun state =>
  .ok (.string (typeNameIn state.heap value)) state

def minArity : Builtin → Nat
  | .setAdd _ | .setDiscard _ | .setRemove _ | .setIntersection _ | .setDifference _ | .setSymmetricDifference _ | .setSuperset _ | .setSubset _
  | .len | .type | .range | .abs | .any | .all | .enumerate | .sorted | .reversed | .listAppend _ | .listExtend _
  | .dictGet _ | .dictPop _ | .dictSetDefault _ | .listRemove _ | .listIndex _ | .stringAffix _ _ | .stringSearch _ _ | .boundSearch .. | .stringPartition _ _
  | .stringRemoveAffix _ _ | .stringJoin _ | .stringRender _ | .extremum _ | .intConvert | .bytesConvert | .hash | .ord | .host .report | .host .freeze | .host .makeModule => 1
  | .bool | .list | .tuple | .dict | .zip | .set | .fail | .print | .floatConvert | .setUnion _ | .setUpdate _ | .setClear _ | .setPop _ | .listClear _ | .dictClear _ | .dictPopItem _ | .dictSnapshot _ _
  | .listPop _ | .dictUpdate _ | .stringFormat _ | .stringSplit _ _ | .stringSplitLines _ | .stringStrip _ _
  | .stringIsSpace _ | .stringCharacter _ _ | .stringCase _ _ | .stringCaseConversion _ _ | .stringElems _ | .stringElemOrds _ | .stringCodepoints _ _ | .bytesElems _ | .host .catchError | .host .matches => 0
  | .host (.makeObject _) => 0
  | .listInsert _ | .stringReplace _ | .host .floatEq => 2

/-- Bounds for fixed-arity checks; variadic `zip`, `min`, `max`, `fail` and `print` do not use this maximum. -/
def maxArity : Builtin → Nat
  | .range | .sorted | .listIndex _ | .stringAffix _ _ | .stringSearch _ _ | .stringReplace _ => 3
  | .setClear _ | .setPop _ | .listClear _ | .dictClear _ | .dictPopItem _ | .dictSnapshot _ _
  | .stringIsSpace _ | .stringCharacter _ _ | .stringCase _ _ | .stringCaseConversion _ _ | .stringElems _ | .stringElemOrds _ | .stringCodepoints _ _ | .bytesElems _ => 0
  | .enumerate | .intConvert | .dictGet _ | .dictPop _ | .dictSetDefault _ | .listInsert _ | .stringSplit _ _
  | .host .floatEq | .host .matches => 2
  | .host (.makeObject _) => 0
  | _ => 1

def arityError (id : Builtin) (supplied : Nat) : Error :=
  match id, supplied with
  | .intConvert, 0 => .missingArguments ["x"]
  | .host .catchError, _ => .builtinArity id 1 1 supplied
  | .host .matches, _ => .builtinArity id 2 2 supplied
  | _, _ => .builtinArity id (minArity id) (maxArity id) supplied

def rangeInteger : Lists.Value → Except Error Int
  | .scalar (.int i) => .ok i
  | value => .error (.builtinType .range value)

/-- Check the normalized constructor operands in positional order. -/
def checkedRange (start stop step : Lists.Value) : Except Error Lists.Value := do
  let first ← rangeInteger start
  let last ← rangeInteger stop
  let stride ← rangeInteger step
  if h : stride = 0 then throw .zeroRangeStep
  else pure (.range ⟨first, last, stride, h⟩)

def rangeArgs : List Lists.Value → Except Error Lists.Value
  | [stop] => checkedRange (.scalar (.int 0)) stop (.scalar (.int 1))
  | [start, stop] => checkedRange start stop (.scalar (.int 1))
  | [start, stop, step] => checkedRange start stop step
  | args => .error (arityError .range args.length)

/-- Read a collection snapshot or collect a range cursor in order. This
operation runs no Starlark code and leaves iterator guards alone. -/
def items (id : Builtin) : Lists.Value → Meaning (List Lists.Value)
  | value@(.list _) | value@(.tuple _) | value@(.dict _) =>
    Prod.snd <$> iterationSource value
  | .range span => pure (Cursor.ofRange span).collect
  | .stringElems bytes => pure (stringElemsValues bytes)
  | .stringElemOrds bytes => pure (Cursor.stringElemOrds bytes 0).collect
  | value@(.bytesElems payload) =>
    if id = .list then fromExcept (BytesElems.listItems payload) else throw (.builtinType id value)
  | value@(.stringCodepoints ordinal bytes) =>
    if id = .len then throw (.builtinType id value) else pure ((⟨⟨bytes⟩, 0⟩ : RuneCursor).collect ordinal)
  | value => throw (.builtinType id value)

def countValue (count : Nat) : Lists.Value := .scalar (.int (Int.ofNat count))

/-- The set cell stores one representative per member. Read its live
cardinality without iterating, rehashing, or checking mutation guards. -/
def lenSetAt (address : Address) : Meaning Lists.Value := fun state =>
  if state.setCardinality then
    fromExcept ((GoSet.Runtime.readCell state.heap address).map fun row => countValue row.1.length) state
  else .error (.builtinType .len (.set address)) state

def boolValue (value : Bool) : Lists.Value := .scalar (.bool value)

def absValue : Lists.Value → Meaning Lists.Value
  | .scalar (.int value) => pure (countValue value.natAbs)
  | .scalar (.float value) => pure (.scalar (.float (Binary64.abs value)))
  | value => throw (.builtinType .abs value)

/-- Test yielded values in order. A decisive truth value or an error ends the scan. -/
def truthCursor (stop : Bool) (cursor : Cursor) (state : State) : Outcome Lists.Value :=
  match _step : cursor.advance with
  | none => .ok (boolValue (!stop)) state
  | some (value, rest) =>
    Outcome.resume (truth value state) fun flag next =>
      if flag = stop then .ok (boolValue stop) next else truthCursor stop rest next
termination_by cursor.remaining
decreasing_by exact Cursor.advance_decreases _step

def runeView? : Lists.Value → Option (Bool × RuneCursor)
  | .stringCodepoints ordinal bytes => some (ordinal, ⟨⟨bytes⟩, 0⟩)
  | _ => none

/-- The snapshot and truth reads run no user code, so no iterator guard needs to be installed. -/
def quantify (id : Builtin) (stop : Bool) (value : Lists.Value) (state : State) : Outcome Lists.Value :=
  match runeView? value with
  | some (ordinal, cursor) => .ok (boolValue (cursor.test ordinal stop)) state
  | none =>
    match acquireIterator value state with
    | .error error next => .error (if error = .notIterable then .builtinType id value else error) next
    | .ok (_, cursor) next => truthCursor stop cursor next

/-- Check the iterable carrier before the mutation guard. Its fields are
read by the extension only once the receiver can be edited. -/
def extendAt (address : Address) (source : Lists.Value) : Meaning Lists.Value :=
  if isIterable source then do
    extendList address source
    return .scalar .none
  else throw (.builtinType (.listExtend address) source)

def clearAt (address : Address) : Meaning Lists.Value := do
  editList address fun _ => .ok []
  return .scalar .none

/-- List method arguments use the signed 64-bit native-int range of the
pinned Go oracle. -/
def listMethodIndex (overflow : Int → Error) : Lists.Value → Except Error Int :=
  checkedNativeMethodInt (fun _ => .indexType) overflow

def listPopIndex (length : Nat) : Option Lists.Value → Except Error (Fin length)
  | none => normalizeIndex length (.scalar (.int (Int.ofNat length - 1)))
  | some value => do
    let index ← listMethodIndex .listPopIndexOverflow value
    normalizeIndex length (.scalar (.int index))

/-- Read and validate the reached index before the mutation guards. Return
the original value and edit only the receiver's cell. -/
def popListAt (address : Address) (index : Option Lists.Value) : Meaning Lists.Value := do
  let elements ← listElements address
  let position ← fromExcept (listPopIndex elements.length index)
  editList address fun _ => .ok (elements.eraseIdx position.val)
  return elements[position.val]'position.isLt

/-- Convert the argument before the mutation guards. Clip against the
live length only when the edit is reached. -/
def insertListAt (address : Address) (index value : Lists.Value) : Meaning Lists.Value := do
  let index ← fromExcept (listMethodIndex .listInsertIndexOverflow index)
  editList address fun fields =>
    let position := min fields.length (offsetIndex fields.length index).toNat
    .ok (fields.insertIdx position value)
  return .scalar .none

/-- Read the canonical key code in the reached table. Only a miss selects
the default. A hit may itself carry `None`. -/
def getAt (address : Address) (key fallback : Lists.Value) : Meaning Lists.Value := fun state =>
  match Comparison.lookupDictionary state.heap address key with
  | .ok (some entry) => .ok entry.value state
  | .ok none => .ok fallback state
  | .error error => .error error state

/-- Deletion runs through the guarded edit. The returned value is read
from the original reached table. A miss preserves that state exactly. -/
def popAt (address : Address) (key : Lists.Value) (fallback : Option Lists.Value) : Meaning Lists.Value :=
  fun state =>
    Outcome.resume (eraseDict address key state) fun () final =>
      match Comparison.lookupDictionary state.heap address key with
      | .error error => .error error state
      | .ok (some entry) => .ok entry.value final
      | .ok none =>
        match fallback with
        | some value => .ok value state
        | none => .error (.missingKey key) state

/-- Read before checking mutation guards. A hit returns the stored value
even when the receiver is frozen or has an active iterator. -/
def setDefaultAt (address : Address) (key fallback : Lists.Value) : Meaning Lists.Value := fun state =>
  match Comparison.lookupDictionary state.heap address key with
  | .error error => .error error state
  | .ok (some entry) => .ok entry.value state
  | .ok none => (writeDict address key fallback >>= fun () => pure fallback) state

/-- Select the first live row before the mutation guard, then allocate its
pair only after a successful deletion. -/
def popItemAt (address : Address) : Meaning Lists.Value := fun state =>
  match Comparison.dictionaryEntries state.heap address with
  | .error error => .error error state
  | .ok [] => .error (.emptyDictionary address) state
  | .ok (row :: rows) =>
    (editCell address (fun _ => .ok (.dict rows)) >>= fun () =>
      allocateTuple [row.key, row.value]) state

def clearDictAt (address : Address) : Meaning Lists.Value := do
  clearDict address
  return .scalar .none

/-- Copy field references in dictionary order. Only items allocates a
fresh immutable pair per row, using the ordinary tuple allocator. -/
def snapshotFields : DictSnapshot → List Entry → Meaning (List Lists.Value)
  | .keys, rows => pure (rows.map Entry.key)
  | .values, rows => pure (rows.map Entry.value)
  | .items, rows => rows.mapM fun row => allocateTuple [row.key, row.value]

/-- Read one reached table and allocate a new list. The read runs without
an iterator or mutability guard. -/
def snapshotAt (kind : DictSnapshot) (address : Address) : Meaning Lists.Value := fun state =>
  match Comparison.dictionaryEntries state.heap address with
  | .error error => .error error state
  | .ok rows => (snapshotFields kind rows >>= allocate) state

def unary : Builtin → Lists.Value → Meaning Lists.Value
  | .bool, value => boolValue <$> truth value
  | .len, .string text => pure (countValue text.utf8ByteSize)
  | .len, .rawString text => pure (countValue text.bytes.size)
  | .len, .bytes payload => pure (countValue payload.size)
  | .len, .stringElems bytes | .len, .stringElemOrds bytes => pure (countValue bytes.size)
  | .len, .range span => pure (countValue span.length)
  | .len, .set address => lenSetAt address
  | .len, value => (countValue ∘ List.length) <$> items .len value
  | .type, value => typeAt value
  | .list, value => items .list value >>= allocate
  | .tuple, value => items .tuple value >>= allocateTuple
  | .set, value => GoSet.Runtime.allocate (some value)
  | .range, value => fromExcept (rangeArgs [value])
  | .abs, value => absValue value
  | .any, value => quantify .any true value
  | .all, value => quantify .all false value
  | .enumerate, value => enumerateAt value none
  | .reversed, value => reversedAt value
  | .zip, value => zipAt [value]
  | .sorted, value => sortedCall ⟨[value], []⟩
  | .extremum kind, value => extremumCall kind ⟨[value], []⟩
  | .intConvert, value => intCall ⟨[value], []⟩
  | .bytesConvert, value => bytesCall ⟨[value], []⟩
  | .floatConvert, value => floatCall ⟨[value], []⟩
  | .fail, value => failCall ⟨[value], []⟩
  | .print, value => Print.Native.call ⟨[value], []⟩
  | .host .report, value => Report.call ⟨[value], []⟩
  | .host .catchError, value => Catch.withoutDispatch ⟨[value], []⟩
  | .host .matches, value => Matches.call ⟨[value], []⟩
  | .host .freeze, value => Freeze.call ⟨[value], []⟩
  | .host .makeModule, value => ModuleObject.call ⟨[value], []⟩
  | .hash, value => hashAt value
  | .ord, value => ordAt value
  | .dict, value => constructDict ⟨[value], []⟩
  | .stringRender kind, value => stringRenderCallAt kind value
  | .setAdd address, key => GoSet.addAt address key
  | .setDiscard address, key => GoSet.discardAt address key
  | .setRemove address, key => GoSet.removeAt address key
  | .setUnion address, value => GoSet.unionAt address (some value)
  | .setIntersection address, value => GoSet.intersectionAt address value
  | .setDifference address, value => GoSet.differenceAt address value
  | .setSymmetricDifference address, value => GoSet.symmetricDifferenceAt address value
  | .setSuperset address, value => GoSet.supersetAt address value
  | .setSubset address, value => GoSet.subsetAt address value
  | .setUpdate address, value => GoSet.updateAt address (some value)
  | .listAppend address, value => appendMethodAt address value
  | .listExtend address, value => extendAt address value
  | .listPop address, value => popListAt address (some value)
  | .listRemove address, value => removeListAt address value
  | .listIndex address, value => indexListAt address value none none
  | .stringAffix kind receiver, value => stringAffixAt kind receiver value none none
  | .stringSearch kind receiver, value => stringSearchAt kind receiver value none none
  | .stringPartition kind receiver, value => stringPartitionAt kind receiver value
  | .stringRemoveAffix kind receiver, value => stringRemoveAffixAt kind receiver value
  | .stringSplit kind receiver, sep => stringSplitAt kind receiver (some sep) none
  | .stringJoin receiver, source => stringJoinAt receiver source
  | .stringSplitLines receiver, keepEnds => stringSplitLinesAt receiver (some keepEnds)
  | .stringStrip kind receiver, cutset => stringStripAt kind receiver (some cutset)
  | .dictGet address, key => getAt address key (.scalar .none)
  | .dictPop address, key => popAt address key none
  | .dictSetDefault address, key => setDefaultAt address key (.scalar .none)
  | .dictUpdate address, source => updateAt address (some source) []
  | .stringFormat template, value => formatAt template ⟨[value], []⟩
  | .boundSearch address _ _, _ => throw (.wrongCellKind address)
  | id@(.setClear _), _ | id@(.setPop _), _ | id@(.listClear _), _ | id@(.dictClear _), _ | id@(.listInsert _), _
  | id@(.dictPopItem _), _ | id@(.dictSnapshot _ _), _ | id@(.stringReplace _), _
  | id@(.stringIsSpace _), _ | id@(.stringCharacter _ _), _
  | id@(.stringCase _ _), _ | id@(.stringCaseConversion _ _), _
  | id@(.stringElems _), _ | id@(.stringElemOrds _), _ | id@(.bytesElems _), _
  | id@(.stringCodepoints _ _), _ | id@(.host .floatEq), _
  | id@(.host (.makeObject _)), _ => throw (arityError id 1)

/-- Apply a built-in callable to expanded arguments. Dictionary construction
and update, string format, sorted, extrema, conversions, fail, print and the reporter
handle their own arguments. Other builtins reject keywords before positional arity. -/
def invoke (id : Builtin) (actual : Actual) : Meaning Lists.Value :=
  match id, actual.keywords, actual.positional with
  | .dict, _, _ => constructDict actual
  | .dictUpdate address, _, _ => updateCall address actual
  | .stringFormat template, _, _ => formatAt template actual
  | .sorted, _, _ => sortedCall actual
  | .extremum kind, _, _ => extremumCall kind actual
  | .intConvert, _, _ => intCall actual
  | .bytesConvert, _, _ => bytesCall actual
  | .floatConvert, _, _ => floatCall actual
  | .fail, _, _ => failCall actual
  | .print, _, _ => Print.Native.call actual
  | .host .report, _, _ => Report.call actual
  | .host .catchError, _, _ => Catch.withoutDispatch actual
  | .host .matches, _, _ => Matches.call actual
  | .host .freeze, _, _ => Freeze.call actual
  | .host .makeModule, _, _ => ModuleObject.call actual
  | _, (name, _) :: _, _ => throw (.builtinKeyword id name)
  | _, [], [value] => unary id value
  | _, [], [] =>
    match id with
    | .bool => pure (boolValue false)
    | .list => allocate []
    | .tuple => allocateTuple []
    | .dict => constructDict ⟨[], []⟩
    | .zip => zipAt []
    | .extremum kind => extremumCall kind ⟨[], []⟩
    | .intConvert => intCall ⟨[], []⟩
    | .bytesConvert => bytesCall ⟨[], []⟩
    | .floatConvert => floatCall ⟨[], []⟩
    | .fail => failCall ⟨[], []⟩
    | .print => Print.Native.call ⟨[], []⟩
    | .host .catchError => Catch.withoutDispatch actual
    | .host .matches => Matches.call actual
    | .host .freeze => Freeze.call actual
    | .host .makeModule => ModuleObject.call actual
    | .host (.makeObject kind) => HostObject.allocateEmpty kind
    | .set => GoSet.Runtime.allocate none
    | .listClear address => clearAt address
    | .listPop address => popListAt address none
    | .dictClear address => clearDictAt address
    | .setClear address => GoSet.clearAt address
    | .setPop address => GoSet.popAt address
    | .setUnion address => GoSet.unionAt address none
    | .setUpdate address => GoSet.updateAt address none
    | .dictPopItem address => popItemAt address
    | .dictUpdate address => updateAt address none []
    | .stringFormat template => formatAt template ⟨[], []⟩
    | .dictSnapshot kind address => snapshotAt kind address
    | .stringSplit kind receiver => stringSplitAt kind receiver none none
    | .stringSplitLines receiver => stringSplitLinesAt receiver none
    | .stringStrip kind receiver => stringStripAt kind receiver none
    | .bytesElems payload => pure (.bytesElems payload)
    | .stringElems bytes => pure (.stringElems bytes)
    | .stringElemOrds bytes => pure (.stringElemOrds bytes)
    | .stringCodepoints ordinal bytes => pure (.stringCodepoints ordinal bytes)
    | .stringIsSpace receiver => pure (boolValue (stringIsSpace receiver))
    | .stringCharacter kind receiver => pure (boolValue (stringHasCharacterClass kind receiver))
    | .stringCase kind receiver => pure (boolValue (stringCasePredicate kind receiver))
    | .stringCaseConversion kind receiver => stringCaseConversionAt kind receiver
    | .setAdd _ | .setDiscard _ | .setRemove _ | .setIntersection _ | .setDifference _ | .setSymmetricDifference _ | .setSuperset _ | .setSubset _
    | .len | .type | .range | .abs | .hash | .ord | .any | .all | .enumerate | .sorted | .reversed | .listAppend _ | .listExtend _
    | .dictGet _ | .dictPop _ | .dictSetDefault _ | .listInsert _ | .listRemove _ | .listIndex _
    | .stringAffix _ _ | .stringSearch _ _ | .boundSearch .. | .stringPartition _ _ | .stringRemoveAffix _ _ | .stringReplace _
    | .stringJoin _ | .stringRender _ | .host .floatEq | .host .report =>
      throw (arityError id 0)
  | _, [], first :: second :: rest =>
    match id with
    | .range => fromExcept (rangeArgs (first :: second :: rest))
    | .zip => zipAt (first :: second :: rest)
    | .extremum kind => extremumCall kind actual
    | .intConvert => intCall actual
    | .bytesConvert => bytesCall actual
    | .floatConvert => floatCall actual
    | .fail => failCall actual
    | .print => Print.Native.call actual
    | .host .floatEq =>
      match rest with
      | [] => fromExcept (FloatEq.pair first second)
      | _ => throw (arityError id actual.positional.length)
    | .enumerate =>
      match rest with
      | [] => enumerateAt first (some second)
      | _ => throw (arityError id actual.positional.length)
    | .stringAffix kind receiver =>
      match rest with
      | [] => stringAffixAt kind receiver first (some second) none
      | [last] => stringAffixAt kind receiver first (some second) (some last)
      | _ => throw (arityError id actual.positional.length)
    | .stringSearch kind receiver =>
      match rest with
      | [] => stringSearchAt kind receiver first (some second) none
      | [last] => stringSearchAt kind receiver first (some second) (some last)
      | _ => throw (arityError id actual.positional.length)
    | .stringReplace receiver =>
      match rest with
      | [] => stringReplaceAt receiver first second none
      | [count] => stringReplaceAt receiver first second (some count)
      | _ => throw (arityError id actual.positional.length)
    | .stringSplit kind receiver =>
      match rest with
      | [] => stringSplitAt kind receiver (some first) (some second)
      | _ => throw (arityError id actual.positional.length)
    | .listIndex address =>
      match rest with
      | [] => indexListAt address first (some second) none
      | [last] => indexListAt address first (some second) (some last)
      | _ => throw (arityError id actual.positional.length)
    | .listInsert address =>
      match rest with
      | [] => insertListAt address first second
      | _ => throw (arityError id actual.positional.length)
    | .dictGet address =>
      match rest with
      | [] => getAt address first second
      | _ => throw (arityError id actual.positional.length)
    | .dictPop address =>
      match rest with
      | [] => popAt address first (some second)
      | _ => throw (arityError id actual.positional.length)
    | .dictSetDefault address =>
      match rest with
      | [] => setDefaultAt address first second
      | _ => throw (arityError id actual.positional.length)
    | _ => throw (arityError id actual.positional.length)

end Silmaril.Languages.Starlark.Functions.Builtins
