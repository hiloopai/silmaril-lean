module

public import Silmaril.Languages.Starlark.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists

/-- An index in the shared heap. Allocation appends a fresh cell. -/
abbrev Address := Nat

/-- The three stock dictionary methods that return ordered lists. -/
inductive DictSnapshot where
  | keys | values | items
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def DictSnapshot.name : DictSnapshot → String
  | .keys => "keys"
  | .values => "values"
  | .items => "items"

inductive StringAffix where
  | prefix | suffix
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def StringAffix.name : StringAffix → String
  | .prefix => "startswith"
  | .suffix => "endswith"

def StringAffix.removeName : StringAffix → String
  | .prefix => "removeprefix"
  | .suffix => "removesuffix"

inductive StringSearch where
  | find | rfind | index | rindex | count
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def StringSearch.name : StringSearch → String
  | .find => "find"
  | .rfind => "rfind"
  | .index => "index"
  | .rindex => "rindex"
  | .count => "count"

def StringSearch.reverse : StringSearch → Bool
  | .rfind | .rindex => true
  | .find | .index | .count => false

def StringSearch.requiresMatch : StringSearch → Bool
  | .index | .rindex => true
  | .find | .rfind | .count => false

inductive StringPartition where
  | first | last
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def StringPartition.name : StringPartition → String
  | .first => "partition"
  | .last => "rpartition"

def StringPartition.reverse : StringPartition → Bool
  | .first => false
  | .last => true

inductive StringSplit where
  | left | right
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def StringSplit.name : StringSplit → String
  | .left => "split"
  | .right => "rsplit"

inductive StringStrip where
  | both | left | right
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def StringStrip.name : StringStrip → String
  | .both => "strip"
  | .left => "lstrip"
  | .right => "rstrip"

inductive StringCharacterClass where
  | alpha | digit | alnum
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def StringCharacterClass.name : StringCharacterClass → String
  | .alpha => "isalpha"
  | .digit => "isdigit"
  | .alnum => "isalnum"

inductive StringCasePredicate where
  | lower | upper | title
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def StringCasePredicate.name : StringCasePredicate → String
  | .lower => "islower"
  | .upper => "isupper"
  | .title => "istitle"

inductive StringCaseConversion where
  | lower | upper | capitalize | title
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def StringCaseConversion.name : StringCaseConversion → String
  | .lower => "lower"
  | .upper => "upper"
  | .capitalize => "capitalize"
  | .title => "title"

inductive StringRender where
  | repr | str
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def StringRender.name : StringRender → String
  | .repr => "repr"
  | .str => "str"

inductive ExtremumKind where
  | minimum | maximum
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def ExtremumKind.name : ExtremumKind → String
  | .minimum => "min"
  | .maximum => "max"

def ExtremumKind.order : ExtremumKind → OrderOp
  | .minimum => .lt
  | .maximum => .gt

/-- Tags for admitted host-object protocols, distinct from a module display name. -/
inductive HostObjectKind where
  | hasFields
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def HostObjectKind.name : HostObjectKind → String
  | .hasFields => "hasfields"

/-- Closed host operations that can be explicitly installed for a source
module. None is a universal name, and no entry carries an external callback. -/
inductive HostBuiltin where
  | floatEq
  | report
  | catchError
  | matches
  | freeze
  | makeModule
  | makeObject (kind : HostObjectKind)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def HostBuiltin.sourceName : HostBuiltin → String
  | .floatEq => "_floateq"
  | .report => "error"
  | .catchError => "catch"
  | .matches => "matches"
  | .freeze => "_freeze"
  | .makeModule => "module"
  | .makeObject kind => kind.name

/-- Find an explicitly supplied capability by its canonical source name. -/
def HostBuiltin.resolve (supplied : List HostBuiltin) (name : String) : Option HostBuiltin :=
  supplied.find? (fun id => id.sourceName == name)

@[simp] theorem HostBuiltin.resolve_empty (name : String) : HostBuiltin.resolve [] name = none := rfl

theorem HostBuiltin.resolve_name {supplied : List HostBuiltin} {name : String} {id : HostBuiltin}
    (found : HostBuiltin.resolve supplied name = some id) : id.sourceName = name :=
  beq_iff_eq.mp (List.find?_some (p := fun entry : HostBuiltin => entry.sourceName == name) found)

/-- Built-in callables supported by the resolved shared-store profile. Only
receiver-free entries can be resolved as universal names. -/
inductive Builtin where
  | bool | len | type | list | tuple | dict | range | abs | any | all | set | enumerate | zip | sorted
  | extremum (kind : ExtremumKind)
  | intConvert
  | floatConvert
  | hash | ord | fail | bytesConvert | print
  | host (id : HostBuiltin)
  | reversed
  | stringRender (kind : StringRender)
  | setAdd (receiver : Address)
  | setDiscard (receiver : Address)
  | setRemove (receiver : Address)
  | setClear (receiver : Address)
  | setPop (receiver : Address)
  | setUnion (receiver : Address)
  | setIntersection (receiver : Address)
  | setDifference (receiver : Address)
  | setSymmetricDifference (receiver : Address)
  | setSuperset (receiver : Address)
  | setSubset (receiver : Address)
  | setUpdate (receiver : Address)
  | listAppend (receiver : Address)
  | listExtend (receiver : Address)
  | listClear (receiver : Address)
  | listPop (receiver : Address)
  | listInsert (receiver : Address)
  | listRemove (receiver : Address)
  | listIndex (receiver : Address)
  | dictGet (receiver : Address)
  | dictPop (receiver : Address)
  | dictPopItem (receiver : Address)
  | dictSetDefault (receiver : Address)
  | dictUpdate (receiver : Address)
  | dictClear (receiver : Address)
  | dictSnapshot (kind : DictSnapshot) (receiver : Address)
  | stringAffix (kind : StringAffix) (receiver : String)
  | stringRemoveAffix (kind : StringAffix) (receiver : String)
  | stringSearch (kind : StringSearch) (receiver : String)
  | boundSearch (address : Address) (kind : StringSearch) (receiver : String)
  | stringPartition (kind : StringPartition) (receiver : String)
  | stringReplace (receiver : String)
  | stringJoin (separator : Array UInt8)
  | stringFormat (template : Array UInt8)
  | stringIsSpace (receiver : String)
  | stringCharacter (kind : StringCharacterClass) (receiver : String)
  | stringCase (kind : StringCasePredicate) (receiver : String)
  | stringCaseConversion (kind : StringCaseConversion) (receiver : String)
  | stringSplit (kind : StringSplit) (receiver : String)
  | stringSplitLines (receiver : String)
  | stringStrip (kind : StringStrip) (receiver : String)
  | stringElems (bytes : Array UInt8)
  | stringElemOrds (bytes : Array UInt8)
  | stringCodepoints (ordinal : Bool) (bytes : Array UInt8)
  | bytesElems (payload : Array UInt8)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def Builtin.name : Builtin → String
  | .bool => "bool"
  | .len => "len"
  | .type => "type"
  | .list => "list"
  | .tuple => "tuple"
  | .dict => "dict"
  | .set => "set"
  | .range => "range"
  | .abs => "abs"
  | .any => "any"
  | .all => "all"
  | .enumerate => "enumerate"
  | .zip => "zip"
  | .sorted => "sorted"
  | .extremum kind => kind.name
  | .intConvert => "int"
  | .floatConvert => "float"
  | .hash => "hash"
  | .ord => "ord"
  | .host .floatEq => "floateq"
  | .host .report => "error"
  | .host .catchError => "catch"
  | .host .matches => "matches"
  | .host .freeze => "freeze"
  | .host .makeModule => "module"
  | .host (.makeObject kind) => kind.name
  | .bytesConvert => "bytes"
  | .fail => "fail"
  | .print => "print"
  | .reversed => "reversed"
  | .stringRender kind => kind.name
  | .setAdd _ => "add"
  | .setDiscard _ => "discard"
  | .setRemove _ => "remove"
  | .setClear _ => "clear"
  | .setUnion _ => "union"
  | .setIntersection _ => "intersection"
  | .setDifference _ => "difference"
  | .setSymmetricDifference _ => "symmetric_difference"
  | .setSuperset _ => "issuperset"
  | .setSubset _ => "issubset"
  | .setUpdate _ => "update"
  | .listAppend _ => "append"
  | .listExtend _ => "extend"
  | .listClear _ | .dictClear _ => "clear"
  | .dictGet _ => "get"
  | .listPop _ | .dictPop _ | .setPop _ => "pop"
  | .listInsert _ => "insert"
  | .listRemove _ => "remove"
  | .listIndex _ => "index"
  | .dictPopItem _ => "popitem"
  | .dictSetDefault _ => "setdefault"
  | .dictUpdate _ => "update"
  | .dictSnapshot kind _ => kind.name
  | .stringAffix kind _ => kind.name
  | .stringRemoveAffix kind _ => kind.removeName
  | .stringSearch kind _ | .boundSearch _ kind _ => kind.name
  | .stringPartition kind _ => kind.name
  | .stringReplace _ => "replace"
  | .stringJoin _ => "join"
  | .stringFormat _ => "format"
  | .stringIsSpace _ => "isspace"
  | .stringCharacter kind _ => kind.name
  | .stringCase kind _ => kind.name
  | .stringCaseConversion kind _ => kind.name
  | .stringSplit kind _ => kind.name
  | .stringSplitLines _ => "splitlines"
  | .stringStrip kind _ => kind.name
  | .stringElems _ | .bytesElems _ => "elems"
  | .stringElemOrds _ => "elem_ords"
  | .stringCodepoints ordinal _ => if ordinal then "codepoint_ords" else "codepoints"

/-- Resolve a name after lexical lookup has ruled out a shadowing binding. -/
def Builtin.resolve (name : String) : Option Builtin :=
  ([.bool, .len, .type, .list, .tuple, .dict, .range, .abs, .any, .all, .enumerate, .zip, .sorted,
    .extremum .minimum, .extremum .maximum, .intConvert, .floatConvert, .hash, .ord, .fail, .bytesConvert, .reversed,
    .stringRender .repr, .stringRender .str] : List Builtin).find?
    (fun id => id.name == name)

/-- A checked immutable range, represented without an element list or heap cell. -/
structure RangeValue where
  start : Int
  stop : Int
  step : Int
  nonzero : step ≠ 0
  deriving DecidableEq, Repr

/-- Number of stride steps before the exclusive stop, using exact integers. -/
def RangeValue.length (span : RangeValue) : Nat :=
  let distance := if span.step > 0 then span.stop - span.start else span.start - span.stop
  if distance ≤ 0 then 0 else (distance.toNat - 1) / span.step.natAbs + 1

/-- Apply the range's affine map. This also maps exclusive slice endpoints. -/
def RangeValue.atOffset (span : RangeValue) (offset : Int) : Int :=
  span.start + offset * span.step

/-- Test whether the value has an exact nonnegative stride offset below the length. -/
def RangeValue.contains (span : RangeValue) (value : Int) : Bool :=
  let distance := value - span.start
  let offset := distance / span.step
  decide (distance % span.step = 0 ∧ 0 ≤ offset ∧ offset < (span.length : Int))

/-- Compose a range with its normalized slice offsets without enumerating either. -/
def RangeValue.slice (span offsets : RangeValue) : RangeValue :=
  ⟨span.atOffset offsets.start, span.atOffset offsets.stop, offsets.step * span.step,
    Int.mul_ne_zero offsets.nonzero span.nonzero⟩

/-- Starlark string storage for byte sequences outside Lean's text carrier.
Valid UTF-8 has a unique representation in the ordinary `Value.string` case. -/
structure RawString where
  bytes : Array UInt8
  invalid : ¬ (ByteArray.mk bytes).IsValidUTF8
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

inductive Value where
  | scalar (value : Starlark.Value)
  | list (address : Address)
  | tuple (address : Address)
  | dict (address : Address)
  | set (address : Address)
  | function (address : Address)
  /-- An attribute object reference, not an export table or a mapping. Its historical constructor name is
  retained; its live cell distinguishes a module from a host object. -/
  | moduleObj (address : Address)
  | builtin (id : Builtin)
  | string (text : String)
  | rawString (text : RawString)
  /-- Distinct immutable binary value, even when its payload is valid UTF-8. -/
  | bytes (payload : Array UInt8)
  /-- Immutable view of raw octets as integers, not an indexable string view. -/
  | bytesElems (payload : Array UInt8)
  | stringElems (bytes : Array UInt8)
  | stringElemOrds (bytes : Array UInt8)
  | stringCodepoints (ordinal : Bool) (bytes : Array UInt8)
  | range (span : RangeValue)
  deriving DecidableEq, Repr

/-- Construct an ordinary Starlark string from its bytes. Valid UTF-8 retains
the existing text representation. This conversion preserves every byte. -/
def Value.ofStringBytes (bytes : Array UInt8) : Value :=
  if valid : (ByteArray.mk bytes).IsValidUTF8 then
    .string (String.fromUTF8 ⟨bytes⟩ valid)
  else .rawString ⟨bytes, valid⟩

/-- Lossless observation of the two string representations. -/
def Value.stringBytes? : Value → Option (Array UInt8)
  | .string text => some text.toUTF8.data
  | .rawString text => some text.bytes
  | _ => none

/-- Observe only distinct bytes, never an ordinary string. -/
def Value.bytes? : Value → Option (Array UInt8)
  | .bytes payload => some payload
  | _ => none

/-- The heap edge followed when a value is published or frozen. -/
def Value.address? : Value → Option Address
  | .list address | .tuple address | .dict address | .set address | .function address
  | .moduleObj address => some address
  | .builtin (.setAdd receiver) | .builtin (.setDiscard receiver)
  | .builtin (.setRemove receiver) | .builtin (.setClear receiver) | .builtin (.setPop receiver)
  | .builtin (.setUnion receiver) | .builtin (.setIntersection receiver) | .builtin (.setDifference receiver)
  | .builtin (.setSymmetricDifference receiver) | .builtin (.setSuperset receiver) | .builtin (.setSubset receiver)
  | .builtin (.setUpdate receiver) => some receiver
  | .builtin (.listAppend receiver) | .builtin (.listExtend receiver)
  | .builtin (.listClear receiver) | .builtin (.dictGet receiver)
  | .builtin (.listPop receiver) | .builtin (.listInsert receiver)
  | .builtin (.listRemove receiver) | .builtin (.listIndex receiver)
  | .builtin (.dictClear receiver) | .builtin (.dictSnapshot _ receiver)
  | .builtin (.dictPop receiver) | .builtin (.dictPopItem receiver)
  | .builtin (.dictSetDefault receiver) | .builtin (.dictUpdate receiver) => some receiver
  | .scalar _ | .builtin _ | .string _ | .rawString _ | .bytes _ | .stringElems _ | .stringElemOrds _
  | .stringCodepoints _ _ | .bytesElems _ | .range _ => none

def Value.moduleAddress? : Value → Option Address
  | .moduleObj a => some a
  | _ => none

/-- Canonical scalar dictionary codes. Integers and floats share the numeric tag. -/
inductive ScalarKey where
  | none
  | bool (value : Bool)
  | number (value : Binary64.Number)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

abbrev ScalarKey.int (value : Int) : ScalarKey := .number (.ofInt value)

def ScalarKey.ofValue : Starlark.Value → ScalarKey
  | .none => .none
  | .bool value => .bool value
  | .int value => .int value
  | .float bits => .number (Binary64.decode bits)

/-- Canonical key encoding for tagged leaves and well-bracketed tuples.
A direct binary key is disjoint from both text carriers. -/
inductive KeyPart where
  | scalar (value : ScalarKey)
  | openTuple
  | closeTuple
  | function (address : Address)
  | builtin (id : Builtin)
  | string (text : String)
  | rawString (text : RawString)
  | binary (payload : Array UInt8)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

abbrev Key := List KeyPart

structure Entry where
  key : Value
  keyCode : Key
  value : Value
  deriving DecidableEq, Repr

/-- One free name in the callee, with the address of its defining slot. -/
structure Capture where
  binding : Binding
  address : Address
  localCell : Bool
  deriving DecidableEq, Repr

structure Closure where
  declaration : Nat
  captures : List Capture
  defaults : List (Binding × Value)
  deriving DecidableEq, Repr

inductive Contents where
  | list (elements : List Value)
  | tuple (elements : List Value) (keyCode : Option Key)
  | dict (entries : List Entry)
  /-- Published ordered member snapshot. No same-kind write is admitted. -/
  | set (members : List Value)
  | binding (value : Option Value)
  | function (closure : Closure)
  | boundSearch (kind : StringSearch) (receiver : String)
  | moduleObj (name : Array UInt8) (members : List (String × Value))
  | hostObject (kind : HostObjectKind) (members : List (String × Value))
  deriving DecidableEq, Repr

def Contents.children : Contents → List Address
  | .list elements | .tuple elements _ | .set elements => elements.filterMap Value.address?
  | .dict entries => (entries.flatMap fun entry => [entry.key, entry.value]).filterMap Value.address?
  | .binding value => value.toList.filterMap Value.address?
  | .moduleObj _ members | .hostObject _ members => members.filterMap (fun field => field.2.address?)
  | .boundSearch .. => []
  | .function closure =>
    (closure.captures.filterMap fun capture =>
      if capture.localCell then some capture.address else none) ++
    (closure.defaults.filterMap fun (_, value) => value.address?)

def Contents.sameMutableKind : Contents → Contents → Bool
  | .list _, .list _ | .dict _, .dict _ => true
  | _, _ => false

structure Cell where
  contents : Contents
  frozen : Bool := false
  deriving DecidableEq, Repr

abbrev Heap := Array Cell

/-- A bound string-search reference must name its immutable identity cell and
agree with the method stored there. -/
def Heap.checkBoundSearch (heap : Heap) (address : Address) (kind : StringSearch) (receiver : String) : Bool :=
  match heap[address]? with
  | some cell => decide (cell.contents = .boundSearch kind receiver)
  | none => false

inductive Slot where
  | owned (address : Address)
  | captured (address : Address) (localCell : Bool)
  deriving DecidableEq, Repr

def Slot.address : Slot → Address
  | .owned address | .captured address _ => address

structure State where
  heap : Heap := #[]
  bindings : Binding → Option Value := fun _ => none
  slots : Binding → Option Slot := fun _ => none
  /-- One entry per guarded iterator, with the innermost iterator first. -/
  iterators : List Address := []
  /-- Explicit report sink, in emission order. `none` installs no sink.
  Entries are body bytes, not stack traces or formatted diagnostics. -/
  reports : Option (Array (Array UInt8)) := none
  /-- Explicit print sink, separate from assertion reports. Each entry is
  one complete payload; an empty entry is still an event. -/
  printTrace : Option (Array (Array UInt8)) := none
  /-- Opt in to program-aware callable leaves in source `str` and `repr`. -/
  callableRender : Bool := false
  /-- Retain the operation kind on a reached frozen indexed list write. -/
  frozenListIndexDiagnostic : Bool := false
  /-- Opt in to linked source names when the host catches a re-entry fault. -/
  recursiveCallDiagnostic : Bool := false
  /-- Opt in to fresh identity for admitted bound string-search selections. -/
  boundSearchIdentity : Bool := false
  /-- Opt in to the live set cardinality case of the existing `len` builtin. -/
  setCardinality : Bool := false

inductive MatchesParameter where
  | pattern | str
  deriving Repr, DecidableEq

/-- Recognized Go regexp syntax errors, not omissions or model bounds. -/
inductive RegexInvalid where
  | utf8 | trailingBackslash | escape | missingRepeat | nestedRepeat
  deriving Repr, DecidableEq

/-- Which evaluated operand was bytes in a rejected bytes/string addition. -/
inductive BytesTextOrder where
  | bytesLeft | bytesRight
  deriving Repr, DecidableEq

inductive Error where
  | moduleMemberLimit (count : Nat)
  | missingEmptyHostField (kind : HostObjectKind) (name : String)
  | fieldStoreReceiver (name receiverType : String)
  | fieldStoreFrozen (kind : HostObjectKind)
  | fieldStoreName (name : String) (suggestion : Option String)
  | fieldStoreNameProfile (name : String)
  | fieldStoreMemberLimit (count : Nat)
  | freezeKeywords
  | freezeHeapLimit (size : Nat)
  | freezeFieldLimit (size : Nat)
  | matchesMissing (parameter : MatchesParameter)
  | matchesDuplicate (parameter : MatchesParameter)
  | matchesKeyword (name : String)
  | matchesType (parameter : MatchesParameter) (keyword : Bool) (value : Value)
  | regexInvalid (kind : RegexInvalid)
  | regexUnsupported (token : Char)
  | regexParserBudget
  | regexByteLimit (parameter : MatchesParameter) (size : Nat)
  | catchMissing
  | catchDuplicate
  | catchKeyword (name : String)
  | catchType (keyword : Bool) (value : Value)
  | catchNeedsDispatch
  | reportSinkMissing
  | reportLimit (limit : Nat)
  | printUnexpectedKeyword (name : String)
  | printDuplicateSeparator
  | printSeparatorType (value : Value)
  | printArgumentLimit (supplied : Nat)
  | printSinkMissing
  | printTraceLimit
  | uninitialized (binding : Binding)
  | danglingAddress (address : Address)
  | indexTarget
  | indexType
  | indexRange (index : Int) (length : Nat)
  | stringIndexOverflow (index : Int)
  | bytesIndexOverflow (index : Int)
  | bytesIndexRange (original : Int) (length : Nat)
  | listPopIndexOverflow (index : Int)
  | listInsertIndexOverflow (index : Int)
  | listIndexBoundType (start : Bool) (value : Value)
  | listIndexBoundOverflow (start : Bool) (index : Int)
  | stringAffixBoundType (start : Bool) (value : Value)
  | stringAffixBoundOverflow (start : Bool) (index : Int)
  | stringAffixType (kind : StringAffix) (value : Value)
  | stringAffixElementType (kind : StringAffix) (position : Nat) (value : Value)
  | stringSearchNeedleType (kind : StringSearch) (value : Value)
  | stringSearchBoundType (kind : StringSearch) (start : Bool) (value : Value)
  | stringSearchBoundOverflow (kind : StringSearch) (start : Bool) (index : Int)
  | substringNotFound (kind : StringSearch)
  | stringPartitionSeparatorType (kind : StringPartition) (value : Value)
  | emptyPartitionSeparator (kind : StringPartition)
  | invalidPartitionUTF8 (kind : StringPartition)
  | stringRemoveAffixType (kind : StringAffix) (value : Value)
  | invalidRemovedAffixUTF8 (kind : StringAffix)
  | stringReplaceArgumentType (old : Bool) (value : Value)
  | stringReplaceCountType (value : Value)
  | stringReplaceCountOverflow (count : Int)
  | invalidReplaceUTF8
  | stringSplitCountType (value : Value)
  | stringSplitCountOverflow (count : Int)
  | stringSplitSeparatorType (value : Value)
  | emptySplitSeparator
  | splitWhitespaceCapacityOverflow
  | invalidSplitUTF8
  | stringSplitLinesKeepEndsType (value : Value)
  | stringJoinElementType (value : Value)
  | percentNotEnough
  | percentTooMany
  | percentIncomplete
  | percentIncompleteKey
  | percentMapping
  | percentMissingKey (key : List UInt8)
  | percentUnknown (conversion : UInt8)
  | percentUnsupported (conversion : UInt8)
  | percentIntegerType (conversion : UInt8) (value : Value)
  | percentFloatInfinity (conversion : UInt8)
  | percentFloatNaN (conversion : UInt8)
  | percentFloatType (conversion : UInt8) (value : Value)
  | percentCharacterCode (number : Int)
  | percentCharacterString
  | percentCharacterType (value : Value)
  | formatUnmatchedOpen
  | formatSingleClose
  | formatAutomaticAfterManual
  | formatManualAfterAutomatic
  | formatIndex (index : Nat)
  | formatMissingKeyword (name : List UInt8)
  | formatAttribute (name : List UInt8)
  | formatElement (name : List UInt8)
  | formatNested
  | formatSpec (specification : List UInt8)
  | formatConversion (conversion : List UInt8)
  | formatValue (value : Value) (quoted : Bool)
  | renderListCycle (address : Address)
  | renderDictCycle (address : Address)
  | renderDepthLimit
  | renderWorkLimit
  | setOperand (value : Value)
  | setKeyProfile (value : Value)
  | setWorkLimit
  | setRemoveMissing
  | setPopEmpty
  | setUnionOperand (value : Value)
  | setIntersectionOperand (value : Value)
  | setDifferenceOperand (value : Value)
  | setSymmetricDifferenceOperand (value : Value)
  | setSupersetOperand (value : Value)
  | setSubsetOperand (value : Value)
  | setUpdateOperand (value : Value)
  | setTruthUnsupported
  | stringStripCutsetType (kind : StringStrip) (value : Value)
  | listValueNotFound (method : Builtin) (value : Value)
  | sliceTarget
  | sliceStartType (value : Value)
  | sliceStopType (value : Value)
  | sliceStrideType (value : Value)
  | stringSliceStartOverflow (index : Int)
  | stringSliceStopOverflow (index : Int)
  | stringSliceStrideOverflow (index : Int)
  | zeroSliceStride
  | zeroRangeStep
  | invalidSliceUTF8
  | assignmentTarget
  | bytesAssignmentTarget
  | integerAddType (left right : Value)
  | augmentedType (op : AugmentedOp) (left right : Value)
  | augmentedArithmetic (error : Starlark.RuntimeError)
  | scalarOperation (error : Starlark.RuntimeError)
  | bytesTextAdd (order : BytesTextOrder)
  | repeatCountOutOfRange (count : Int)
  | sequenceSizeLimit (size : Nat)
  | appendTarget
  | frozen (address : Address)
  | frozenListAppend (address : Address)
  | frozenListIndex (address : Address)
  | activeIteration (address : Address)
  | notIterable
  | unpackTarget (value : Value)
  | unpackArity (expected supplied : Nat)
  | wrongCellKind (address : Address)
  | unhashableKey (value : Value)
  | comparisonType (left right : Value)
  | ordTextLength (runes : Nat)
  | ordBytesLength (bytes : Nat)
  | membershipTarget (value : Value)
  | stringMembershipNeedle (value : Value)
  | bytesMembershipNeedle (value : Value)
  | bytesMembershipRange (ordinal : Int)
  | rangeMembershipNeedle (value : Value)
  | comparisonDepth
  | missingKey (key : Value)
  | emptyDictionary (address : Address)
  | dictionaryUpdatePairType (index : Nat) (value : Value)
  | dictionaryUpdatePairLength (index supplied : Nat)
  | duplicateKey (key : Value)
  | unknownDeclaration (declaration : Nat)
  | missingCapture (binding : Binding)
  | missingAttribute (value : Value) (name : String)
  | attributeOperands
  | notCallable
  | arity (expected supplied : Nat)
  | recursiveCall (declaration : Nat)
  /-- No remaining activation permit in the bounded recursive profile. This
  is not a host stack-overflow diagnostic. -/
  | recursiveActivationLimit (declaration : Nat)
  | invalidStar
  | invalidStarStar
  | keywordMustBeString (key : Value)
  | unexpectedKeyword (name : String)
  | multipleArgumentValues (name : String)
  | namedDuplicateArgument (functionName parameter : String)
  | missingArguments (names : List String)
  | namedMissingArguments (functionName : String) (parameters : List String)
  | builtinArity (id : Builtin) (minimum maximum supplied : Nat)
  | builtinKeyword (id : Builtin) (name : String)
  | builtinType (id : Builtin) (value : Value)
  | floatEqArgument (position : Nat) (value : Value)
  | failSeparatorType (value : Value)
  /-- The complete explicit `fail` message, including the fixed prefix. -/
  | explicitFail (message : Array UInt8)
  | enumerateStartType (value : Value)
  | enumerateStartOverflow (index : Int)
  | enumerateWorkLimit (items : Nat)
  | enumerateSequentialLimit (limit : Nat)
  | zipIterable (position : Nat) (value : Value)
  | zipWorkLimit (rows : Nat)
  | zipSequentialLimit (limit : Nat)
  | sortedKeyType (value : Value)
  | sortedReverseType (value : Value)
  | sortedKeyUnsupported
  | sortedWorkLimit (items : Nat)
  | sortedSequentialLimit (limit : Nat)
  | extremumNoArguments (kind : ExtremumKind)
  | extremumEmpty (kind : ExtremumKind)
  | extremumIterable (kind : ExtremumKind) (value : Value)
  | extremumUnexpectedKeyword (kind : ExtremumKind) (name : String)
  | extremumKeyType (kind : ExtremumKind) (value : Value)
  | extremumKeyUnsupported (kind : ExtremumKind)
  | extremumWorkLimit (kind : ExtremumKind) (limit : Nat)
  | intExplicitBase
  | intBaseType (value : Value)
  | intBaseRange (base : Int)
  | intLiteral (base : Nat) (text : Value)
  | intTextLimit (bytes : Nat)
  | floatKeyword
  | floatEmptyText
  | floatLiteral (text : Value)
  | floatIntegerRange
  | floatTextRange
  | floatTextLimit (bytes : Nat)
  | bytesElementType (index : Nat) (value : Value)
  | bytesElementRange (index : Nat) (value : Int)
  | bytesWorkLimit (limit : Nat)
  | floatExponentLimit (adjusted : Int)
  | reversedWorkLimit (length : Nat)
  | reversedSequentialLimit (limit : Nat)
  | intInfinity
  | intNaN
  deriving DecidableEq, Repr

abbrev Outcome := EStateM.Result Error State
abbrev Meaning := EStateM Error State

/-- Apply one primitive to an operand result, preserving its state on failure. -/
def Outcome.resume {α β : Type} (out : Outcome α) (primitive : α → Meaning β) : Outcome β :=
  match out with
  | .ok value state => primitive value state
  | .error error state => .error error state

def State.bindingValue (state : State) (binding : Binding) : Except Error Value :=
  let value : Except Error (Option Value) := match state.slots binding with
    | none => .ok (state.bindings binding)
    | some slot =>
      match state.heap[slot.address]? with
      | none => .error (.danglingAddress slot.address)
      | some ⟨.binding v, _⟩ => .ok v
      | some _ => .error (.wrongCellKind slot.address)
  match value with
  | .ok (some v) => .ok v
  | .ok none => .error (.uninitialized binding)
  | .error error => .error error

def State.read (state : State) : Ref → Outcome Value
  | .predeclared value => .ok (.scalar value) state
  | .bound binding =>
    match state.bindingValue binding with
    | .ok value => .ok value state
    | .error error => .error error state

def State.write (state : State) (binding : Binding) (value : Value) : State :=
  match state.slots binding with
  | none => { state with bindings := fun key => if key = binding then some value else state.bindings key }
  | some (.captured _ _) => state
  | some (.owned address) =>
    match state.heap[address]? with
    | some ⟨.binding _, frozen⟩ =>
      { state with heap := state.heap.setIfInBounds address ⟨.binding (some value), frozen⟩ }
    | _ => state

/-- Install an initially unbound lexical slot in the current activation. -/
def State.allocateSlot (state : State) (binding : Binding) : State :=
  let address := state.heap.size
  { state with
    heap := state.heap.push ⟨.binding none, false⟩
    slots := fun key => if key = binding then some (.owned address) else state.slots key }

def bindValue (binding : Binding) (value : Value) : Meaning Unit := fun state =>
  .ok () (state.write binding value)

def allocate (elements : List Value) : Meaning Value := fun state =>
  .ok (.list state.heap.size) { state with heap := state.heap.push ⟨.list elements, false⟩ }

def getCell (address : Address) : Meaning Cell := fun state =>
  match state.heap[address]? with
  | some cell => .ok cell state
  | none => .error (.danglingAddress address) state

def projectCell {α : Type} (address : Address) (project : Contents → Option α) : Meaning α := do
  let cell ← getCell address
  match project cell.contents with
  | some result => pure result
  | none => throw (.wrongCellKind address)

def listElements (address : Address) : Meaning (List Value) :=
  projectCell address fun
    | .list elements => some elements
    | _ => none

/-- Read an immutable tuple without observing its dictionary key cache. -/
def Heap.tupleFields (heap : Heap) (address : Address) : Except Error (List Value) :=
  match heap[address]? with
  | none => .error (.danglingAddress address)
  | some ⟨.tuple fields _, _⟩ => .ok fields
  | some _ => .error (.wrongCellKind address)

def tupleElements (address : Address) : Meaning (List Value) :=
  projectCell address fun
    | .tuple elements _ => some elements
    | _ => none

def dictEntries (address : Address) : Meaning (List Entry) :=
  projectCell address fun
    | .dict entries => some entries
    | _ => none

/-- Mutable container keys are disallowed, including when frozen. A tuple's
cached key is computed from its fields at construction. Numeric leaves use
the same exact observation as scalar comparison. -/
def State.keyOf (state : State) (value : Value) : Except Error Key :=
  match value with
  | .scalar scalar => .ok [.scalar (ScalarKey.ofValue scalar)]
  | .tuple address =>
    match state.heap[address]? with
    | none => .error (.danglingAddress address)
    | some ⟨.tuple _ (some key), _⟩ => .ok key
    | some ⟨.tuple _ none, _⟩ => .error (.unhashableKey value)
    | some _ => .error (.wrongCellKind address)
  | .bytes payload => .ok [.binary payload]
  | .list _ | .dict _ | .set _ | .range _ | .stringElems _ | .stringElemOrds _
  | .stringCodepoints _ _ | .bytesElems _ | .moduleObj _ => .error (.unhashableKey value)
  | .function address => .ok [.function address]
  | .builtin (.setAdd _) | .builtin (.setDiscard _) | .builtin (.setRemove _) | .builtin (.setClear _) | .builtin (.setPop _)
  | .builtin (.setUnion _) | .builtin (.setIntersection _) | .builtin (.setDifference _) | .builtin (.setSymmetricDifference _) | .builtin (.setSuperset _) | .builtin (.setSubset _) | .builtin (.setUpdate _)
  | .builtin (.listAppend _) | .builtin (.listExtend _)
  | .builtin (.listClear _) | .builtin (.listPop _) | .builtin (.listInsert _) | .builtin (.dictGet _)
  | .builtin (.listRemove _) | .builtin (.listIndex _)
  | .builtin (.dictClear _) | .builtin (.dictSnapshot _ _) | .builtin (.dictPop _)
  | .builtin (.dictSetDefault _) | .builtin (.dictPopItem _) | .builtin (.dictUpdate _)
  | .builtin (.stringAffix _ _) | .builtin (.stringRemoveAffix _ _)
  | .builtin (.stringSearch _ _) | .builtin (.boundSearch ..)
  | .builtin (.stringPartition _ _) | .builtin (.stringReplace _)
  | .builtin (.stringSplit _ _) | .builtin (.stringSplitLines _) | .builtin (.stringStrip _ _)
  | .builtin (.stringJoin _) | .builtin (.stringFormat _) | .builtin (.stringIsSpace _) | .builtin (.stringCharacter _ _)
  | .builtin (.stringCase _ _) | .builtin (.stringCaseConversion _ _) | .builtin (.stringElems _)
  | .builtin (.stringElemOrds _) | .builtin (.stringCodepoints _ _) | .builtin (.bytesElems _) =>
    .error (.unhashableKey value)
  | .builtin id => .ok [.builtin id]
  | .string text => .ok [.string text]
  | .rawString text => .ok [.rawString text]

/-- Tuple allocation retains the narrower field-key profile: admitting a
binary dictionary key does not admit binary leaves in cached tuple keys. -/
def State.tupleFieldKey (state : State) (value : Value) : Option Key :=
  match value with
  | .bytes _ => none
  | _ => (state.keyOf value).toOption

def allocateTuple (elements : List Value) : Meaning Value := fun state =>
  let key := (elements.mapM state.tupleFieldKey).map
    fun parts => .openTuple :: parts.flatten ++ [.closeTuple]
  .ok (.tuple state.heap.size) { state with heap := state.heap.push ⟨.tuple elements key, false⟩ }

def allocateDict (entries : List Entry) : Meaning Value := fun state =>
  .ok (.dict state.heap.size) { state with heap := state.heap.push ⟨.dict entries, false⟩ }

def findEntry (key : Key) (entries : List Entry) : Option Entry :=
  entries.find? fun entry => entry.keyCode == key

/-- Replace only the value of an existing key, retaining its position and original key. -/
def putEntry (entry : Entry) : List Entry → List Entry
  | [] => [entry]
  | old :: rest =>
    if old.keyCode == entry.keyCode then { old with value := entry.value } :: rest
    else old :: putEntry entry rest

/-- Remove the first entry with the canonical code, retaining every other
entry and its position relative to the other survivors. -/
def eraseEntry (code : Key) : List Entry → List Entry
  | [] => []
  | entry :: rest =>
    if entry.keyCode == code then rest else entry :: eraseEntry code rest

/-- Fold the right table in insertion order using the canonical cached key
codes. On overlap, keep the left key and its position and replace its value. -/
def unionEntries (left right : List Entry) : List Entry :=
  right.foldl (fun entries entry => putEntry entry entries) left

def unionDict (left right : Address) : Meaning Value := do
  let lhs ← dictEntries left
  let rhs ← dictEntries right
  allocateDict (unionEntries lhs rhs)

/-- Display entries are checked after both operands evaluate and before the next pair. -/
def addDisplayEntry (entries : List Entry) (key value : Value) : Meaning (List Entry) :=
  fun state =>
    match state.keyOf key with
    | .error error => .error error state
    | .ok keyCode =>
      if (findEntry keyCode entries).isSome then .error (.duplicateKey key) state
      else .ok (entries ++ [⟨key, keyCode, value⟩]) state

def offsetIndex (length index : Int) : Int :=
  if index < 0 then length + index else index

/-- Native method integers in the checked 64-bit Go oracle profile. -/
def checkedNativeMethodInt (typeError : Value → Error) (overflow : Int → Error) :
    Value → Except Error Int
  | .scalar (.int index) =>
    if -9223372036854775808 ≤ index ∧ index ≤ 9223372036854775807 then
      .ok index
    else .error (overflow index)
  | value => .error (typeError value)

/-- Pinned Go's optional bounds for forward windows. Offset negative integers
after signed 32-bit conversion, then clip to the closed endpoint range. -/
def checkedWindowBound (typeError : Value → Error) (overflow : Int → Error) (length default : Nat) :
    Option Value → Except Error Nat
  | none | some (.scalar .none) => .ok default
  | some (.scalar (.int index)) =>
    if -2147483648 ≤ index ∧ index ≤ 2147483647 then
      .ok (min length (offsetIndex length index).toNat)
    else .error (overflow index)
  | some value => .error (typeError value)

/-- Sequence indexes range from `-length` through `length - 1`. -/
def normalizeIndex (length : Nat) : Value → Except Error (Fin length)
  | .scalar (.int index) =>
    let offset := offsetIndex length index
    if h : 0 ≤ offset ∧ offset.toNat < length then .ok ⟨offset.toNat, h.2⟩
    else .error (.indexRange index length)
  | _ => .error .indexType

def fromExcept {α : Type} : Except Error α → Meaning α
  | .ok value => pure value
  | .error error => throw error

/-- Stock method selectors and field names with no binding in the checked heap language. -/
inductive Attribute where
  | append | extend | clear | get | pop | insert | remove | index | popitem | setdefault | update | add | discard | union | intersection | difference | symmetricDifference | superset | subset
  | snapshot (kind : DictSnapshot)
  | affix (kind : StringAffix)
  | removeAffix (kind : StringAffix)
  | partition (kind : StringPartition)
  | split (kind : StringSplit)
  | strip (kind : StringStrip)
  | character (kind : StringCharacterClass)
  | stringCase (kind : StringCasePredicate)
  | stringCaseConversion (kind : StringCaseConversion)
  | find | rfind | rindex | count | replace | splitlines | join | format | isspace | elems | elemOrds
  | codepoints (ordinal : Bool)
  | unbound (name : String)
  deriving DecidableEq, Repr

def Attribute.bind : Attribute → Value → Option Builtin
  | .add, .set address => some (.setAdd address)
  | .discard, .set address => some (.setDiscard address)
  | .union, .set address => some (.setUnion address)
  | .intersection, .set address => some (.setIntersection address)
  | .difference, .set address => some (.setDifference address)
  | .symmetricDifference, .set address => some (.setSymmetricDifference address)
  | .superset, .set address => some (.setSuperset address)
  | .subset, .set address => some (.setSubset address)
  | .append, .list address => some (.listAppend address)
  | .extend, .list address => some (.listExtend address)
  | .clear, .list address => some (.listClear address)
  | .clear, .dict address => some (.dictClear address)
  | .clear, .set address => some (.setClear address)
  | .get, .dict address => some (.dictGet address)
  | .pop, .list address => some (.listPop address)
  | .pop, .dict address => some (.dictPop address)
  | .pop, .set address => some (.setPop address)
  | .insert, .list address => some (.listInsert address)
  | .remove, .list address => some (.listRemove address)
  | .remove, .set address => some (.setRemove address)
  | .index, .list address => some (.listIndex address)
  | .index, .string text => some (.stringSearch .index text)
  | .find, .string text => some (.stringSearch .find text)
  | .rfind, .string text => some (.stringSearch .rfind text)
  | .rindex, .string text => some (.stringSearch .rindex text)
  | .count, .string text => some (.stringSearch .count text)
  | .replace, .string text => some (.stringReplace text)
  | .popitem, .dict address => some (.dictPopItem address)
  | .setdefault, .dict address => some (.dictSetDefault address)
  | .update, .dict address => some (.dictUpdate address)
  | .update, .set address => some (.setUpdate address)
  | .snapshot kind, .dict address => some (.dictSnapshot kind address)
  | .affix kind, .string text => some (.stringAffix kind text)
  | .removeAffix kind, .string text => some (.stringRemoveAffix kind text)
  | .partition kind, .string text => some (.stringPartition kind text)
  | .split kind, .string text => some (.stringSplit kind text)
  | .splitlines, .string text => some (.stringSplitLines text)
  | .join, .string text => some (.stringJoin text.toUTF8.data)
  | .join, .rawString text => some (.stringJoin text.bytes)
  | .format, .string text => some (.stringFormat text.toUTF8.data)
  | .format, .rawString text => some (.stringFormat text.bytes)
  | .isspace, .string text => some (.stringIsSpace text)
  | .character kind, .string text => some (.stringCharacter kind text)
  | .stringCase kind, .string text => some (.stringCase kind text)
  | .stringCaseConversion kind, .string text => some (.stringCaseConversion kind text)
  | .strip kind, .string text => some (.stringStrip kind text)
  | .elems, .string text => some (.stringElems text.toUTF8.data)
  | .elems, .rawString text => some (.stringElems text.bytes)
  | .elems, .bytes payload => some (.bytesElems payload)
  | .elemOrds, .string text => some (.stringElemOrds text.toUTF8.data)
  | .elemOrds, .rawString text => some (.stringElemOrds text.bytes)
  | .codepoints ordinal, .string text => some (.stringCodepoints ordinal text.toUTF8.data)
  | .codepoints ordinal, .rawString text => some (.stringCodepoints ordinal text.bytes)
  | _, _ => none

def Attribute.name : Attribute → String
  | .add => "add"
  | .discard => "discard"
  | .union => "union"
  | .intersection => "intersection"
  | .difference => "difference"
  | .symmetricDifference => "symmetric_difference"
  | .superset => "issuperset"
  | .subset => "issubset"
  | .append => "append"
  | .extend => "extend"
  | .clear => "clear"
  | .get => "get"
  | .pop => "pop"
  | .insert => "insert"
  | .remove => "remove"
  | .index => "index"
  | .find => "find"
  | .rfind => "rfind"
  | .rindex => "rindex"
  | .count => "count"
  | .replace => "replace"
  | .popitem => "popitem"
  | .setdefault => "setdefault"
  | .update => "update"
  | .snapshot kind => kind.name
  | .affix kind => kind.name
  | .removeAffix kind => kind.removeName
  | .partition kind => kind.name
  | .split kind => kind.name
  | .splitlines => "splitlines"
  | .join => "join"
  | .format => "format"
  | .isspace => "isspace"
  | .elems => "elems"
  | .elemOrds => "elem_ords"
  | .codepoints ordinal => if ordinal then "codepoint_ords" else "codepoints"
  | .character kind => kind.name
  | .stringCase kind => kind.name
  | .stringCaseConversion kind => kind.name
  | .strip kind => kind.name
  | .unbound name => name

def Attribute.resolve (name : String) : Option Attribute :=
  let selectors : List Attribute :=
    [.append, .extend, .clear, .get, .pop, .insert, .remove, .index, .popitem, .setdefault, .update, .add, .discard,
     .union, .intersection, .difference, .symmetricDifference, .superset, .subset, .snapshot .keys, .snapshot .values, .snapshot .items, .affix .prefix, .affix .suffix,
     .find, .rfind, .rindex, .count, .partition .first, .partition .last,
     .removeAffix .prefix, .removeAffix .suffix, .replace, .split .left, .split .right,
     .strip .both, .strip .left, .strip .right, .splitlines, .join, .format, .isspace, .elems, .elemOrds, .codepoints false, .codepoints true,
     .character .alpha, .character .digit, .character .alnum,
     .stringCase .lower, .stringCase .upper, .stringCase .title,
     .stringCaseConversion .lower, .stringCaseConversion .upper,
     .stringCaseConversion .capitalize, .stringCaseConversion .title]
  selectors.find? (fun selector => selector.name == name)

/-- Read one named object's data without consulting ambient module exports. -/
def Heap.moduleData (heap : Heap) (address : Address) : Except Error (Array UInt8 × List (String × Value)) :=
  match heap[address]? with
  | none => .error (.danglingAddress address)
  | some ⟨.moduleObj name members, _⟩ => .ok (name, members)
  | some _ => .error (.wrongCellKind address)

/-- Constructed module members are stored in ascending name order. No field
lookup binds a new receiver or copies a stored value. -/
def Heap.moduleAttrNames (heap : Heap) (address : Address) : Except Error (List String) :=
  (heap.moduleData address).map fun data => data.2.map Prod.fst

def Heap.moduleAttr (heap : Heap) (address : Address) (name : String) : Except Error Value := do
  let (_, members) ← heap.moduleData address
  let some field := members.find? (fun field => field.1 == name) |
    throw (.missingAttribute (.moduleObj address) name)
  return field.2

inductive ObjectTag where
  | module (displayName : Array UInt8)
  | host (kind : HostObjectKind)
  deriving DecidableEq, Repr

/-- Read one live attribute object. `moduleData` remains restricted to modules. -/
def Heap.objectData (heap : Heap) (address : Address) : Except Error (ObjectTag × List (String × Value)) :=
  match heap[address]? with
  | none => .error (.danglingAddress address)
  | some ⟨.moduleObj name members, _⟩ => .ok (.module name, members)
  | some ⟨.hostObject kind members, _⟩ => .ok (.host kind, members)
  | some _ => .error (.wrongCellKind address)

/-- A hit returns the live field reference. A missing field on an empty host
object has no candidate for a spelling suggestion. -/
def Heap.objectAttr (heap : Heap) (address : Address) (name : String) : Except Error Value := do
  let (tag, members) ← heap.objectData address
  match members.find? (fun field => field.1 == name), tag, members with
  | some field, _, _ => return field.2
  | none, .host kind, [] => throw (.missingEmptyHostField kind name)
  | none, _, _ => throw (.missingAttribute (.moduleObj address) name)

/-- An attribute object reads its actual named member. On other carriers,
selection binds a known method without reading a heap cell. -/
def Attribute.selectOne (selector : Attribute) (heap : Heap) (receiver : Value) : Except Error Value :=
  match receiver.moduleAddress? with
  | some address => heap.objectAttr address selector.name
  | none =>
    match selector.bind receiver with
    | some method => .ok (.builtin method)
    | none => .error (.missingAttribute receiver selector.name)

/-- Fresh binding belongs to selection from a concrete text receiver, not to
reading a previously stored callable from an attribute object. -/
def Attribute.searchSelection (enabled : Bool) : Value → Builtin → Option (StringSearch × String)
  | .string _, .stringSearch kind text => if enabled then some (kind, text) else none
  | _, _ => none

def Attribute.finishSelection (receiver : Value) (state : State) : Except Error Value → Outcome Value
  | .ok (.builtin method) =>
    match searchSelection state.boundSearchIdentity receiver method with
    | some (kind, text) => .ok (.builtin (.boundSearch state.heap.size kind text))
        {state with heap := state.heap.push ⟨.boundSearch kind text, true⟩}
    | none => .ok (.builtin method) state
  | result => fromExcept result state

def Attribute.select (selector : Attribute) : List Value → Meaning Value
  | [receiver] => fun state => finishSelection receiver state (selector.selectOne state.heap receiver)
  | _ => throw .attributeOperands

/-- Shared ordinary operators, including the heap operations on values. -/
inductive ScalarOp where
  | unary (op : UnaryOp)
  | binary (op : BinaryOp)
  | select (selector : Attribute)
  deriving DecidableEq, Repr

def ScalarOp.evalUnary (op : UnaryOp) : List Value → Starlark.Result Starlark.Value
  | [.scalar operand] => Starlark.applyUnary op operand
  | _ => .error (.unaryType op)

def ScalarOp.evalBinary : BinaryOp → List Value → Starlark.Result Starlark.Value
  | op, [.scalar left, .scalar right] => Starlark.applyBinary op left right
  | .div, [.scalar (.int dividend), _] => Starlark.applyIntDivision dividend none
  | op, _ => .error (.binaryType op)

/-- Maximum result bytes for strings or immediate element slots for lists and tuples. -/
def sequenceSizeLimit : Nat := 65536

def checkSequenceSize (size : Nat) : Except Error Unit :=
  if size ≤ sequenceSizeLimit then .ok () else .error (.sequenceSizeLimit size)

/-- Go bypasses count conversion for empty sequences. For nonempty sequences
it checks the signed 32-bit count before treating nonpositive counts as empty. -/
def checkedRepeatCount (size : Nat) (count : Int) : Except Error Nat := do
  if size = 0 then return 0
  if count < -2147483648 || count > 2147483647 then
    throw (.repeatCountOutOfRange count)
  checkSequenceSize (size * count.toNat)
  return count.toNat

/-- Copy the references in source order without traversing their objects. -/
def repeatFields {α : Type} (fields : List α) (copies : Nat) : List α :=
  (List.replicate copies fields).flatten

def concatenateContainers (elements : Address → Meaning (List Value))
    (pack : List Value → Meaning Value) (left right : Address) : Meaning Value := do
  let lhs ← elements left
  let rhs ← elements right
  fromExcept (checkSequenceSize (lhs.length + rhs.length))
  pack (lhs ++ rhs)

def repeatContainer (elements : Address → Meaning (List Value))
    (pack : List Value → Meaning Value) (address : Address) (count : Int) : Meaning Value := do
  let fields ← elements address
  let copies ← fromExcept (checkedRepeatCount fields.length count)
  pack (repeatFields fields copies)

/-- The text-only operations retain their existing UTF-8 result check. -/
def decodeString (bytes : ByteArray) (invalid : Error) : Except Error Value :=
  match String.fromUTF8? bytes with
  | some text => .ok (.string text)
  | none => .error invalid

def readSequence (elements : List Value) (index : Value) : Meaning Value := do
  let i ← fromExcept (normalizeIndex elements.length index)
  pure (elements[i.val]'(i.isLt))

def readDict (address : Address) (key : Value) : Meaning Value := do
  let entries ← dictEntries address
  fun state =>
    match state.keyOf key with
    | .error error => .error error state
    | .ok keyCode =>
      match findEntry keyCode entries with
      | some entry => .ok entry.value state
      | none => .error (.missingKey key) state

/-- A byte ordinal is unsigned, including bytes in a raw string fragment. -/
def byteOrdinal (byte : UInt8) : Value := .scalar (.int byte.toNat)

/-- Signed 32-bit conversion precedes byte bounds for byte-backed sequences. -/
def normalizeStringIndex (length : Nat) (index : Value) : Except Error (Fin length) :=
  match index with
  | .scalar (.int i) =>
    if -2147483648 ≤ i ∧ i ≤ 2147483647 then normalizeIndex length index
    else .error (.stringIndexOverflow i)
  | _ => .error .indexType

def readStringIndex (bytes : Array UInt8) (index : Value) : Except Error Value := do
  let offset ← normalizeStringIndex bytes.size index
  pure (Value.ofStringBytes #[bytes[offset.val]'(offset.isLt)])

/-- Only binary index reads attach the bytes receiver kind. Bounds retain
both the signed original index (not the offset) and the reached byte count. -/
def binaryIndexError : Error → Error
  | .stringIndexOverflow index => .bytesIndexOverflow index
  | .indexRange original length => .bytesIndexRange original length
  | error => error

def readBytesIndex (bytes : Array UInt8) (index : Value) : Except Error Value := do
  let offset ← (normalizeStringIndex bytes.size index).mapError binaryIndexError
  pure (.bytes #[bytes[offset.val]'(offset.isLt)])

def readIndex (receiver index : Value) : Meaning Value :=
  match receiver with
  | .scalar _ | .function _ | .moduleObj _ | .builtin _ | .set _ | .stringCodepoints _ _ | .bytesElems _ => throw .indexTarget
  | .bytes bytes => fromExcept (readBytesIndex bytes index)
  | .string text => fromExcept (readStringIndex text.toUTF8.data index)
  | .rawString text => fromExcept (readStringIndex text.bytes index)
  | .stringElems bytes => fromExcept do
    let offset ← normalizeIndex bytes.size index
    pure (Value.ofStringBytes #[bytes[offset.val]'(offset.isLt)])
  | .stringElemOrds bytes => fromExcept do
    let offset ← normalizeIndex bytes.size index
    pure (byteOrdinal (bytes[offset.val]'(offset.isLt)))
  | .range span => fromExcept do
    let offset ← normalizeIndex span.length index
    pure (.scalar (.int (span.atOffset offset.val)))
  | .list address => listElements address >>= fun elements => readSequence elements index
  | .tuple address => tupleElements address >>= fun elements => readSequence elements index
  | .dict address => readDict address index

def sliceInteger (typeError : Value → Error) : Value → Except Error (Option Int)
  | .scalar .none => .ok none
  | .scalar (.int i) => .ok (some i)
  | value => .error (typeError value)

def sliceBound (length low high default : Int) (bound : Option Int) : Int :=
  match bound with
  | none => default
  | some index => max low (min high (offsetIndex length index))

def normalizeSliceBounds (length : Nat) (lo hi : Option Int) (step : Int)
    (nonzero : step ≠ 0) : RangeValue :=
  let n : Int := length
  if step > 0 then
    ⟨sliceBound n 0 n 0 lo, sliceBound n 0 n n hi, step, nonzero⟩
  else
    ⟨sliceBound n (-1) (n - 1) (n - 1) lo, sliceBound n (-1) (n - 1) (-1) hi, step, nonzero⟩

/-- Check stride, start and stop in that order and normalize them in index space. -/
def normalizeSlice (length : Nat) (start stop stride : Value) : Except Error RangeValue := do
  let step := (← sliceInteger .sliceStrideType stride).getD 1
  if zero : step = 0 then throw .zeroSliceStride
  else
    let lo ← sliceInteger .sliceStartType start
    let hi ← sliceInteger .sliceStopType stop
    return normalizeSliceBounds length lo hi step zero

/-- Visit the input in index order, returning selected elements in stride order. -/
def sliceFields {α : Type} (elements : List α) (offsets : RangeValue) : List α :=
  if offsets.step > 0 then
    elements.zipIdx.filterMap fun (value, i) =>
      let index : Int := i
      if offsets.start ≤ index ∧ index < offsets.stop ∧ (index - offsets.start) % offsets.step = 0
      then some value else none
  else
    (elements.zipIdx.filterMap fun (value, i) =>
      let index : Int := i
      if offsets.stop < index ∧ index ≤ offsets.start ∧ (offsets.start - index) % (-offsets.step) = 0
      then some value else none).reverse

def sliceElements {α : Type} (elements : List α) (start stop stride : Value) : Except Error (List α) := do
  return sliceFields elements (← normalizeSlice elements.length start stop stride)

def stringSliceInteger (typeError : Value → Error) (overflow : Int → Error)
    (value : Value) : Except Error (Option Int) := do
  let bound ← sliceInteger typeError value
  match bound with
  | some i => if i < -2147483648 || i > 2147483647 then .error (overflow i) else .ok bound
  | none => .ok none

/-- Byte-backed slices (ordinary strings and distinct bytes) use signed 32-bit
bounds. The legacy slice diagnostics apply to either receiver; Go does not
include the receiver's type in these errors. Other slice profiles are unchanged. -/
def normalizeStringSlice (length : Nat) (start stop stride : Value) : Except Error RangeValue := do
  let step := (← stringSliceInteger .sliceStrideType .stringSliceStrideOverflow stride).getD 1
  if zero : step = 0 then throw .zeroSliceStride
  else
    let lo ← stringSliceInteger .sliceStartType .stringSliceStartOverflow start
    let hi ← stringSliceInteger .sliceStopType .stringSliceStopOverflow stop
    return normalizeSliceBounds length lo hi step zero

def readStringSlice (source : Array UInt8) (start stop stride : Value) : Except Error Value := do
  let offsets ← normalizeStringSlice source.size start stop stride
  return Value.ofStringBytes (sliceFields source.toList offsets).toArray

def readBytesSlice (source : Array UInt8) (start stop stride : Value) : Except Error Value := do
  let offsets ← normalizeStringSlice source.size start stop stride
  return .bytes (sliceFields source.toList offsets).toArray

/-- Read a slice after all operands have run. Lists and tuples get a fresh
shallow copy. Byte-backed sequences preserve their selected bytes and type.
Ranges compose descriptors. -/
def readSlice (receiver start stop stride : Value) : Meaning Value :=
  match receiver with
  | .list address => do
    let elements ← listElements address
    allocate (← fromExcept (sliceElements elements start stop stride))
  | .tuple address => do
    let elements ← tupleElements address
    allocateTuple (← fromExcept (sliceElements elements start stop stride))
  | .string text => fromExcept (readStringSlice text.toUTF8.data start stop stride)
  | .rawString text => fromExcept (readStringSlice text.bytes start stop stride)
  | .bytes bytes => fromExcept (readBytesSlice bytes start stop stride)
  | .range span => fromExcept do
    let offsets ← normalizeSlice span.length start stop stride
    pure (.range (span.slice offsets))
  | _ => throw .sliceTarget

/-- Lowered slices supply four values in evaluation order, with `None` for
omitted bounds. A malformed operand spine has no slice target. -/
def readSliceOperands : List Value → Meaning Value
  | [receiver, start, stop, stride] => readSlice receiver start stop stride
  | _ => throw .sliceTarget

/-- Check mutability before applying a same-kind edit to the current cell. -/
def editCell (address : Address) (edit : Contents → Except Error Contents) : Meaning Unit := do
  let cell ← getCell address
  fun state =>
    if cell.frozen then .error (.frozen address) state
    else if state.iterators.contains address then .error (.activeIteration address) state
    else
      match edit cell.contents with
      | .error error => .error error state
      | .ok contents =>
        if cell.contents.sameMutableKind contents then
          .ok () { state with heap := state.heap.setIfInBounds address { cell with contents } }
        else .error (.wrongCellKind address) state

/-- Guard a primitive list edit before computing its replacement fields. -/
def editList (address : Address) (edit : List Value → Except Error (List Value)) : Meaning Unit :=
  editCell address fun
    | .list elements => Contents.list <$> edit elements
    | _ => .error (.wrongCellKind address)

/-- Empty the live dictionary while retaining its address. -/
def clearDict (address : Address) : Meaning Unit :=
  editCell address fun _ => .ok (.dict [])

/-- Check the left guard even for an empty or aliased right table. The
already validated right rows are read from the reached heap and copied by
reference. The result is the original left address. -/
def unionDictInPlace (left right : Address) : Meaning Value := fun state =>
  Outcome.resume (editCell left (fun
    | .dict lhs =>
      match dictEntries right state with
      | .ok rhs _ => .ok (.dict (unionEntries lhs rhs))
      | .error error _ => .error error
    | _ => .error (.wrongCellKind left)) state) fun () => pure (.dict left)

/-- List edits validate their operands before the mutable-cell write. -/
def updateCell (address : Address) (edit : List Value → Except Error (List Value)) :
    Meaning Unit := do
  let elements ← listElements address
  let replacement ← fromExcept (edit elements)
  editCell address fun _ => .ok (.list replacement)

def writeDict (address : Address) (key value : Value) : Meaning Unit :=
  fun state => editCell address (fun
    | .dict entries => do
      let keyCode ← state.keyOf key
      return .dict (putEntry ⟨key, keyCode, value⟩ entries)
    | _ => .error (.wrongCellKind address)) state

/-- Validate the key after the shared mutation guard, then erase its row. -/
def eraseDict (address : Address) (key : Value) : Meaning Unit :=
  fun state => editCell address (fun
    | .dict entries => do
      let keyCode ← state.keyOf key
      return .dict (eraseEntry keyCode entries)
    | _ => .error (.wrongCellKind address)) state

/-- Insert one pair into the dictionary under construction. A duplicate leaves
the accepted prefix intact. Key checks and insertion order match `addDisplayEntry`. -/
def insertDisplayEntry (receiver key value : Value) : Meaning Unit :=
  match receiver with
  | .dict address => do
    let entries ← dictEntries address
    let extended ← addDisplayEntry entries key value
    editCell address fun _ => .ok (.dict extended)
  | _ => throw .assignmentTarget

/-- Refine only the frozen guard from a validated indexed list write. Its
reached state and address are unchanged; other operations keep `.frozen`. -/
def indexedListWriteError (enabled : Bool) (error : Error) : Error :=
  if enabled then
    match error with
    | .frozen address => .frozenListIndex address
    | other => other
  else error

def indexedListWriteResult (enabled : Bool) : Outcome Unit → Outcome Unit
  | .error error state => .error (indexedListWriteError enabled error) state
  | .ok value state => .ok value state

def writeListIndex (address : Address) (index value : Value) : Meaning Unit :=
  updateCell address fun elements => do
    let i ← normalizeIndex elements.length index
    pure (elements.set i.val value)

def writeIndex (receiver index value : Value) : Meaning Unit :=
  match receiver with
  | .scalar _ | .tuple _ | .function _ | .moduleObj _ | .builtin _ | .string _ | .rawString _ | .bytes _
  | .stringElems _ | .stringElemOrds _ | .stringCodepoints _ _ | .bytesElems _ | .range _ | .set _ => throw .assignmentTarget
  | .list address => fun state =>
    indexedListWriteResult state.frozenListIndexDiagnostic (writeListIndex address index value state)
  | .dict address => writeDict address index value

/-- Plain source stores discriminate the reached receiver before interpreting
its key. Immutable bytes never enter a mutable or indexed-store branch. -/
def writePlainIndex (receiver index value : Value) : Meaning Unit :=
  match receiver with
  | .bytes _ => throw .bytesAssignmentTarget
  | _ => writeIndex receiver index value

def appendAt (address : Address) (value : Value) : Meaning Value := do
  updateCell address fun elements => .ok (elements ++ [value])
  return .scalar .none

/-- Retain the operation name for a reached frozen bound-method append.
The generic list mutation primitive and every other outcome stay unchanged. -/
def appendMethodResult : Outcome Value → Outcome Value
  | .error err state => .error (match err with
    | .frozen address => .frozenListAppend address
    | other => other) state
  | .ok value state => .ok value state

def appendMethodAt (address : Address) (value : Value) : Meaning Value :=
  fun state => appendMethodResult (appendAt address value state)

inductive ComparisonOp where
  | eq | ne | mem | notMem
  | ordered (op : OrderOp)
  deriving DecidableEq, Repr

/-- Resolved syntax indexed by the type of its result. The list element spine,
expressions and statements share a structural recursion principle. -/
inductive Code : Type → Type where
  | scalar (value : Starlark.Value) : Code Value
  | builtin (id : Builtin) : Code Value
  | string (text : String) : Code Value
  | bytes (payload : Array UInt8) : Code Value
  | read (ref : Ref) : Code Value
  | list (elements : Code (List Value)) : Code Value
  | tuple (elements : Code (List Value)) : Code Value
  | dict (entries : Code (List Entry)) : Code Value
  | noEntries : Code (List Entry)
  /-- The earlier runs first, then this key and value. -/
  | entry (earlier : Code (List Entry)) (key value : Code Value) : Code (List Entry)
  | empty : Code (List Value)
  | cons (head : Code Value) (tail : Code (List Value)) : Code (List Value)
  | index (receiver index : Code Value) : Code Value
  | slice (operands : Code (List Value)) : Code Value
  | compare (op : ComparisonOp) (left right : Code Value) : Code Value
  | scalarOp (op : ScalarOp) (operands : Code (List Value)) : Code Value
  | append (receiver argument : Code Value) : Code Value
  | pass : Code Unit
  | eval (expr : Code Value) : Code Unit
  | assign (binding : Binding) (rhs : Code Value) : Code Unit
  | setIndex (receiver index rhs : Code Value) : Code Unit
  | seq (first rest : Code Unit) : Code Unit

abbrev Expr := Code Value
abbrev Stmt := Code Unit

end Silmaril.Languages.Starlark.Lists
