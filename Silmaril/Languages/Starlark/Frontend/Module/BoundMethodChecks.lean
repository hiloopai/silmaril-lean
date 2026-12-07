module

public import Silmaril.Languages.Starlark.Lists.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Defs
import Silmaril.Languages.Starlark.Frontend.Module.Thms
import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Modules (globalSlot fileSlot)
open Lists (Address Attribute State)

public inductive MethodFailure where
  | receiver | argument
  | arity (selector : Attribute) (count : Nat)
  | keyword (selector : Attribute)
  | iterating (selector : Attribute)
  | extendType (source : Lists.Value)
  | methodIndexType (selector : Attribute) (input : Lists.Value)
  | methodIndexOverflow (selector : Attribute) (index : Int)
  | popBounds (index : Int) (length : Nat)
  | missingListValue (selector : Attribute) (needle : Lists.Value)
  | indexBoundType (start : Bool) (source : Lists.Value)
  | indexBoundOverflow (start : Bool) (index : Int)
  | searchDepth
  | affixBoundType (start : Bool) (source : Lists.Value)
  | affixBoundOverflow (start : Bool) (index : Int)
  | affixPatternType (kind : Lists.StringAffix) (source : Lists.Value)
  | affixElementType (kind : Lists.StringAffix) (position : Nat) (source : Lists.Value)
  | stringNeedleType (kind : Lists.StringSearch) (source : Lists.Value)
  | stringBoundType (kind : Lists.StringSearch) (start : Bool) (source : Lists.Value)
  | stringBoundOverflow (kind : Lists.StringSearch) (start : Bool) (index : Int)
  | missingSubstring (kind : Lists.StringSearch)
  | partitionSeparatorType (kind : Lists.StringPartition) (source : Lists.Value)
  | emptyPartitionSeparator (kind : Lists.StringPartition)
  | missingRawAttribute (name : String) (bytes : Array UInt8)
  | removeAffixType (kind : Lists.StringAffix) (source : Lists.Value)
  | replaceArgumentType (old : Bool) (source : Lists.Value)
  | replaceCountType (source : Lists.Value)
  | replaceCountOverflow (count : Int)
  | replaceSize (bytes : Nat)
  | splitCountType (kind : Lists.StringSplit) (source : Lists.Value)
  | splitCountOverflow (kind : Lists.StringSplit) (count : Int)
  | splitSeparatorType (source : Lists.Value)
  | emptySplitSeparator
  | splitCapacityOverflow
  | splitSize (fields : Nat)
  | splitLinesKeepEndsType (source : Lists.Value)
  | joinIterableType (source : Lists.Value)
  | joinElementType (source : Lists.Value)
  | joinSize (bytes : Nat)
  | caseConversionSize (bytes : Nat)
  | stripCutsetType (kind : Lists.StringStrip) (source : Lists.Value)
  deriving DecidableEq

private def listMutationVerb : Attribute → String
  | .append => "append to"
  | .pop => "pop from"
  | .insert => "insert into"
  | .remove => "remove from"
  | selector => selector.name

public def MethodFailure.goMessage : MethodFailure → String
  | .receiver => "int has no .append field or method"
  | .argument => "len: value of type int has no len"
  | .arity selector count =>
    let want := match selector with
      | .clear | .isspace | .character _ | .stringCase _ | .stringCaseConversion _ => "0"
      | .pop | .strip _ | .splitlines => "at most 1"
      | .insert => "2"
      | .replace => if count < 2 then "at least 2" else "at most 3"
      | .split _ => "at most 2"
      | .index | .find | .rfind | .rindex | .count | .affix _ =>
        if count = 0 then "at least 1" else "at most 3"
      | _ => "1"
    s!"{selector.name}: got {count} arguments, want {want}"
  | .keyword selector => s!"{selector.name}: unexpected keyword arguments"
  | .iterating selector => s!"cannot {listMutationVerb selector} list during iteration"
  | .extendType source => s!"extend: for parameter 1: got {Functions.Builtins.typeName source}, want iterable"
  | .methodIndexType selector input =>
    s!"{selector.name}: for parameter 1: got {Functions.Builtins.typeName input}, want int"
  | .methodIndexOverflow selector index =>
    s!"{selector.name}: for parameter 1: {index} out of range (want value in signed 64-bit range)"
  | .popBounds index 0 => s!"pop: index {index} out of range: empty list"
  | .popBounds index length => s!"pop: list index {index} out of range [{-(Int.ofNat length)}:{length - 1}]"
  | .missingListValue .remove _ => "remove: element not found"
  | .missingListValue _ _ => "index: value not in list"
  | .indexBoundType start source | .affixBoundType start source =>
    s!"invalid {if start then "start" else "end"} index: got {Functions.Builtins.typeName source}, want int"
  | .indexBoundOverflow start index | .affixBoundOverflow start index =>
    s!"invalid {if start then "start" else "end"} index: {index} out of range"
  | .searchDepth => "comparison exceeded maximum recursion depth"
  | .affixPatternType kind source =>
    s!"{kind.name}: got {Functions.Builtins.typeName source}, want string or tuple of string"
  | .affixElementType kind position source =>
    s!"{kind.name}: want string, got {Functions.Builtins.typeName source}, for element {position}"

  | .stringNeedleType kind source =>
    s!"{kind.name}: for parameter 1: got {Functions.Builtins.typeName source}, want string"
  | .stringBoundType kind start source =>
    s!"{kind.name}: invalid {if start then "start" else "end"} index: got {Functions.Builtins.typeName source}, want int"
  | .stringBoundOverflow kind start index =>
    s!"{kind.name}: invalid {if start then "start" else "end"} index: {index} out of range"
  | .missingSubstring kind => s!"{kind.name}: substring not found"
  | .partitionSeparatorType kind source =>
    s!"{kind.name}: for parameter 1: got {Functions.Builtins.typeName source}, want string"
  | .emptyPartitionSeparator kind => s!"{kind.name}: empty separator"
  | .missingRawAttribute name _ => s!"string has no .{name} field or method"
  | .removeAffixType kind source =>
    s!"{kind.removeName}: for parameter 1: got {Functions.Builtins.typeName source}, want string"

  | .replaceArgumentType old source =>
    s!"replace: for parameter {if old then "1" else "2"}: got {Functions.Builtins.typeName source}, want string"
  | .replaceCountType source => s!"replace: for parameter 3: got {Functions.Builtins.typeName source}, want int"
  | .replaceCountOverflow count => s!"replace: for parameter 3: {count} out of range (want value in signed 64-bit range)"
  | .replaceSize bytes => s!"replacement result exceeds the checked sequence limit: {bytes} bytes"

  | .splitCountType kind source =>
    s!"{kind.name}: for parameter 2: got {Functions.Builtins.typeName source}, want int"
  | .splitCountOverflow kind count =>
    s!"{kind.name}: for parameter 2: {count} out of range (want value in signed 64-bit range)"
  | .splitSeparatorType source => s!"split: got {Functions.Builtins.typeName source} for separator, want string"
  | .emptySplitSeparator => "split: empty separator"
  | .splitCapacityOverflow => "reverse whitespace split exceeds the native capacity range"
  | .splitSize fields => s!"split result exceeds the checked sequence limit: {fields} fields"
  | .joinIterableType source => s!"join: for parameter 1: got {Functions.Builtins.typeName source}, want iterable"
  | .joinElementType source => s!"join: in list, want string, got {Functions.Builtins.typeName source}"
  | .caseConversionSize bytes => s!"case conversion result exceeds the checked sequence limit: {bytes} bytes"
  | .joinSize bytes => s!"join result exceeds the checked sequence limit: {bytes} bytes"
  | .splitLinesKeepEndsType source =>
    s!"splitlines: for parameter 1: got {Functions.Builtins.typeName source}, want bool"
  | .stripCutsetType kind source =>
    s!"{kind.name}: for parameter 1: got {Functions.Builtins.typeName source}, want string"

public structure MethodControl where
  name : String
  source : String
  expected : Except MethodFailure Int
  target : List Int
  effects : Int

private def setup :=
  "# 雪\ntarget=[7]\nalias=target\nevents=[0]\n" ++
    "def note(mark,value):\n  events[0]=events[0]*10+mark\n  return value\n"

public def appendControls : List MethodControl := [
  ⟨"append-direct-live-receiver", setup ++
    "def receiver():\n  return note(1,alias)\ndef payload():\n  alias[0]=31\n  return note(2,9)\n" ++
    "result=receiver().append(payload())\nout=len(target) if result == None else 0",
    .ok 2, [31,9], 12⟩,
  ⟨"append-saved-survives-rebinding", setup ++
    "def run():\n  current=alias\n  saved=current.append\n  current=[]\n" ++
    "  current.append(8)\n  saved(note(1,9))\n  return current[0]*10+target[1]\nout=run()",
    .ok 89, [7,9], 1⟩,
  ⟨"append-returned-value-and-spread", setup ++
    "def pick():\n  return [target.append for i in [0]][0]\n" ++
    "saved=pick()\nsaved(*[note(1,9)], **{})\n" ++
    "other=[]\nchild=[45]\nother.append(child)\nchild[0]=8\n" ++
    "out=len(target)*10+other[0][0] if saved else 0",
    .ok 28, [7,9], 1⟩,
  ⟨"append-grouped-subscript-receiver", setup ++
    "(note(1,[alias])[0].append)(note(2,9))\nout=target[1]", .ok 9, [7,9], 12⟩,
  ⟨"append-receiver-error-before-arguments", setup ++
    "out=note(1,3).append(note(2,9))", .error .receiver, [7], 1⟩,
  ⟨"append-first-argument-error", setup ++
    "out=alias.append(len(note(1,9)),note(2,8))", .error .argument, [7], 1⟩,
  ⟨"append-extra-arguments-after-effects", setup ++
    "out=note(1,alias).append(note(2,9),note(3,8))", .error (.arity .append 2), [7], 123⟩,
  ⟨"append-missing-argument", setup ++
    "out=note(1,alias).append()", .error (.arity .append 0), [7], 1⟩,
  ⟨"append-saved-active-iterator", setup ++
    "saved=alias.append\ndef run():\n  for item in target:\n    saved(note(1,9))\n    break\n  return len(target)\nout=run()",
    .error (.iterating .append), [7], 1⟩,
  ⟨"append-keywords-before-arity-and-guard", setup ++
    "def run():\n  for item in target:\n    alias.append(note(1,8),note(2,9),x=note(3,10))\n    break\n  return 0\nout=run()",
    .error (.keyword .append), [7], 123⟩]

public def extendClearControls : List MethodControl := [
  ⟨"extend-saved-self-through-alias", setup ++
    "def payload():\n  alias[0]=31\n  return note(2,alias)\n" ++
    "def run():\n  current=target\n  saved=note(1,current).extend\n  current=[8]\n" ++
    "  result=saved(payload())\n  return current[0]*100+target[1] if result == None else 0\nout=run()",
    .ok 831, [31,31], 12⟩,
  ⟨"extend-supported-iterables-in-order", setup ++
    "target.extend(note(1,(8,9)))\ntarget.extend(note(2,{11:0,10:0}))\n" ++
    "target.extend(*[note(3,range(6,1,-2))], **{})\nout=len(target)",
    .ok 8, [7,8,9,11,10,6,4,2], 123⟩,
  ⟨"extend-self-retains-child-addresses", setup ++
    "child=[11]\nother=[child]\nother.extend(other)\nchild[0]=12\nout=other[0][0]*100+other[1][0]",
    .ok 1212, [7], 0⟩,
  ⟨"extend-reads-an-iterated-source", setup ++
    "source=[8,9]\ndef run():\n  for item in source:\n    target.extend(note(1,source))\n    break\n" ++
    "  return len(source)*10+len(target)\nout=run()", .ok 23, [7,8,9], 1⟩,
  ⟨"extend-arg-error-before-guard", setup ++
    "def run():\n  for item in target:\n    target.extend(len(note(1,9)))\n    break\n  return 0\nout=run()",
    .error .argument, [7], 1⟩,
  ⟨"extend-reached-active-iterator", setup ++
    "saved=target.extend\ndef run():\n  for item in target:\n    saved(note(1,alias))\n    break\n" ++
    "  return len(target)\nout=run()", .error (.iterating .extend), [7], 1⟩,
  ⟨"extend-active-iterator-even-when-empty-source", setup ++
    "def run():\n  for item in target:\n    target.extend(note(1,()))\n    break\n  return len(target)\nout=run()",
    .error (.iterating .extend), [7], 1⟩,
  ⟨"extend-type-before-iterator-guard", setup ++
    "def run():\n  for item in target:\n    target.extend(note(1,9))\n    break\n  return 0\nout=run()",
    .error (.extendType (.scalar (.int 9))), [7], 1⟩,
  ⟨"extend-plain-string-excluded", setup ++ "result=alias.extend(note(1,'xy'))\nout=len(target)",
    .error (.extendType (.string "xy")), [7], 1⟩,
  ⟨"extend-keywords-before-type-and-guard", setup ++
    "def run():\n  for item in target:\n    alias.extend(note(1,8),note(2,9),x=note(3,10))\n    break\n" ++
    "  return 0\nout=run()", .error (.keyword .extend), [7], 123⟩,
  ⟨"clear-saved-survives-rebinding", setup ++
    "def run():\n  current=alias\n  saved=note(1,current).clear\n  current=[8]\n" ++
    "  result=saved()\n  return len(target)*10+current[0] if result == None else 0\nout=run()",
    .ok 8, [], 1⟩,
  ⟨"clear-reached-active-iterator", setup ++
    "def run():\n  for item in target:\n    note(1,alias).clear()\n    break\n  return len(target)\nout=run()",
    .error (.iterating .clear), [7], 1⟩,
  ⟨"clear-arity-before-guard", setup ++
    "def run():\n  for item in target:\n    note(1,alias).clear(note(2,9))\n    break\n  return 0\nout=run()",
    .error (.arity .clear 1), [7], 12⟩]

private def int (n : Int) : Lists.Value := .scalar (.int n)

private def caller : State :=
  ({ heap := #[⟨.list [int 63], false⟩], iterators := [0] } : State).write (globalSlot "marker") (int 42)

private def methodMatches (address : Address) (selector : Attribute) (method : Lists.Builtin) : Bool :=
  let receiver := match method with
    | .stringJoin bytes => Lists.Value.ofStringBytes bytes
    | .stringAffix _ text | .stringSearch _ text | .stringPartition _ text | .stringRemoveAffix _ text =>
      Lists.Value.string text
    | .stringReplace text | .stringSplit _ text | .stringStrip _ text | .stringSplitLines text
    | .stringIsSpace text | .stringCharacter _ text | .stringCase _ text
    | .stringCaseConversion _ text =>
      Lists.Value.string text
    | _ => Lists.Value.list address
  selector.bind receiver == some method

private def sameArgument (expected actual : Lists.Value) : Bool :=
  match expected, actual with
  | .list _, .list _ | .tuple _, .tuple _ => true
  | _, _ => expected == actual

private def failureMatches (address : Address) (expected : MethodFailure) (actual : Lists.Error) : Bool :=
  match expected, actual with
  | .receiver, .missingAttribute (.scalar (.int 3)) "append"
  | .argument, .builtinType .len (.scalar (.int 9)) => true
  | .arity selector count, .builtinArity id minimum maximum supplied =>
    let (lo, hi) : Nat × Nat := match selector with
      | .clear | .isspace | .character _ | .stringCase _ | .stringCaseConversion _ => (0, 0)
      | .pop | .strip _ | .splitlines => (0, 1)
      | .insert => (2, 2)
      | .replace => (2, 3)
      | .split _ => (0, 2)
      | .index | .find | .rfind | .rindex | .count | .affix _ => (1, 3)
      | _ => (1, 1)
    methodMatches address selector id && minimum == lo && maximum == hi && supplied == count
  | .keyword .splitlines, .builtinKeyword (.stringSplitLines _) "keepends" => true
  | .keyword .replace, .builtinKeyword (.stringReplace _) "count" => true
  | .keyword (.split kind), .builtinKeyword (.stringSplit actual _) "sep" => kind == actual
  | .keyword selector, .builtinKeyword id "x" => methodMatches address selector id
  | .iterating _, .activeIteration bound => bound == address
  | .extendType input, .builtinType (.listExtend bound) value => bound == address && input == value
  | .methodIndexType _ _, .indexType => true
  | .methodIndexOverflow .pop expected, .listPopIndexOverflow actual
  | .methodIndexOverflow .insert expected, .listInsertIndexOverflow actual => expected == actual
  | .popBounds expected length, .indexRange actual reached => expected == actual && length == reached
  | .missingListValue selector needle, .listValueNotFound method value =>
    some method == selector.bind (.list address) && needle == value
  | .indexBoundType start input, .listIndexBoundType actualStart value => start == actualStart && input == value
  | .indexBoundOverflow start expected, .listIndexBoundOverflow actualStart actual =>
    start == actualStart && expected == actual
  | .searchDepth, .comparisonDepth => true
  | .affixBoundType start input, .stringAffixBoundType actualStart value =>
    start == actualStart && sameArgument input value
  | .affixBoundOverflow start expected, .stringAffixBoundOverflow actualStart actual =>
    start == actualStart && expected == actual
  | .affixPatternType kind expected, .stringAffixType actualKind actual =>
    kind == actualKind && sameArgument expected actual
  | .affixElementType kind position expected, .stringAffixElementType actualKind actualPosition actual =>
    kind == actualKind && position == actualPosition && sameArgument expected actual
  | .stringNeedleType kind expected, .stringSearchNeedleType actualKind actual =>
    kind == actualKind && sameArgument expected actual
  | .stringBoundType kind start expected, .stringSearchBoundType actualKind actualStart actual =>
    kind == actualKind && start == actualStart && sameArgument expected actual
  | .stringBoundOverflow kind start expected, .stringSearchBoundOverflow actualKind actualStart actual =>
    kind == actualKind && start == actualStart && expected == actual
  | .missingSubstring kind, .substringNotFound actualKind => kind == actualKind
  | .partitionSeparatorType kind input, .stringPartitionSeparatorType actualKind value =>
    kind == actualKind && sameArgument input value
  | .emptyPartitionSeparator kind, .emptyPartitionSeparator actualKind => kind == actualKind
  | .missingRawAttribute name bytes, .missingAttribute (.rawString fragment) actual =>
    name == actual && bytes == fragment.bytes
  | .removeAffixType kind input, .stringRemoveAffixType actualKind value =>
    kind == actualKind && sameArgument input value
  | .replaceArgumentType old input, .stringReplaceArgumentType actualOld value =>
    old == actualOld && sameArgument input value
  | .replaceCountType input, .stringReplaceCountType value => input == value
  | .replaceCountOverflow count, .stringReplaceCountOverflow actual => count == actual
  | .replaceSize bytes, .sequenceSizeLimit actual => bytes == actual
  | .splitCountType _ input, .stringSplitCountType value => input == value
  | .splitCountOverflow _ count, .stringSplitCountOverflow actual => count == actual
  | .splitSeparatorType input, .stringSplitSeparatorType value => sameArgument input value
  | .emptySplitSeparator, .emptySplitSeparator => true
  | .splitCapacityOverflow, .splitWhitespaceCapacityOverflow => true
  | .splitSize fields, .sequenceSizeLimit actual => fields == actual
  | .joinIterableType input, .builtinType (.stringJoin _) value => sameArgument input value
  | .joinElementType input, .stringJoinElementType value => sameArgument input value
  | .joinSize bytes, .sequenceSizeLimit actual
  | .caseConversionSize bytes, .sequenceSizeLimit actual => bytes == actual
  | .splitLinesKeepEndsType input, .stringSplitLinesKeepEndsType value => sameArgument input value
  | .stripCutsetType kind input, .stringStripCutsetType actual value =>
    kind == actual && sameArgument input value
  | _, _ => false

private def runControlWith (host : Modules.Catalog) (control : MethodControl) : Bool := Id.run do
  let .ok parsed := parseUtf8 control.source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let result := Modules.initializeModule resolved.program host resolved.source caller
  let final := match result with | .ok _ state | .error _ state => state
  let frame := { final with slots := (Modules.enter resolved.source caller).slots }
  let value := frame.bindingValue ∘ globalSlot
  let .ok (.list target) := value "target" | return false
  let .ok (.list events) := value "events" | return false
  let reaches (frozen : Bool) :=
    final.heap[target]? == some ⟨.list (control.target.map int), frozen⟩ &&
    final.heap[events]? == some ⟨.list [int control.effects], frozen⟩
  return (value "alias").toOption == some (.list target) && final.iterators == caller.iterators &&
    (final.bindingValue (globalSlot "marker")).toOption == some (int 42) &&
    match control.expected, result with
    | .ok expected, .ok published _ =>
      published.exports.lookup "out" == some (int expected) && reaches true
    | .error expected, .error (.runtime actual) _ =>
      failureMatches target expected actual && (value "out").toOption.isNone && reaches false
    | _, _ => false

private def runControl (control : MethodControl) : Bool := runControlWith (fun _ => none) control

#guard appendControls.all runControl && extendClearControls.all runControl

public def appendProducerLabel := "methods"
public def appendProducer :=
  "def make():\n  return [7].append\nsaved=make()"
public def appendFrozenConsumer :=
  "load('methods','saved')\nevents=[0]\ndef payload():\n  events[0]=1\n  return [9]\nout=saved(payload())"

-- Only the bound value publishes the receiver. Applying it retains the
-- argument allocation and mutation even though the original list stays frozen.
#guard Id.run do
  let entries : Array Loader.TextEntry :=
    #[⟨appendProducer.toUTF8, []⟩, ⟨appendFrozenConsumer.toUTF8, [(appendProducerLabel, 0)]⟩]
  let .ok prepared := Loader.prepare entries | return false
  match prepared.load 1 ⟨caller, []⟩ with
  | .error (.initialization 1 (.runtime (.frozenListAppend target))) final =>
    let some producer := final.cache.lookup 0 | return false
    let some (.builtin (.listAppend bound)) := producer.exports.lookup "saved" | return false
    return target == bound && final.cache.map Prod.fst == [0] &&
      final.runtime.heap[target]? == some ⟨.list [int 7], true⟩ &&
      final.runtime.heap.toList.contains ⟨.list [int 1], false⟩ &&
      final.runtime.heap.toList.getLast? == some ⟨.list [int 9], false⟩ &&
      final.runtime.iterators == caller.iterators
  | _ => return false

public structure FrozenMethodControl where
  name : String
  method : Attribute
  source : String
  error : Option MethodFailure
  allocation : Bool

public def FrozenMethodControl.producer (control : FrozenMethodControl) : String :=
  s!"def make():\n  return [7].{control.method.name}\nsaved=make()"

public def FrozenMethodControl.goMessage (control : FrozenMethodControl) : String :=
  match control.error with
  | some error => error.goMessage
  | none => s!"cannot {listMutationVerb control.method} frozen list"

private def frozenSetup :=
  "load('methods','saved')\nevents=[0]\ndef note(mark,value):\n  events[0]=mark\n  return value\n"

public def frozenExtendClearControls : List FrozenMethodControl := [
  ⟨"extend-frozen-through-bound-export", .extend, frozenSetup ++ "out=saved(note(1,[9]))", none, true⟩,
  ⟨"extend-type-before-frozen-guard", .extend, frozenSetup ++ "out=saved(note(1,9))",
    some (.extendType (.scalar (.int 9))), false⟩,
  ⟨"clear-frozen-through-bound-export", .clear, frozenSetup ++ "out=note(1,saved)()", none, false⟩,
  ⟨"clear-arity-before-frozen-guard", .clear, frozenSetup ++ "out=saved(note(1,[9]))",
    some (.arity .clear 1), true⟩]

private def frozenReached (control : FrozenMethodControl) : Bool := Id.run do
  let entries : Array Loader.TextEntry :=
    #[⟨control.producer.toUTF8, []⟩, ⟨control.source.toUTF8, [(appendProducerLabel, 0)]⟩]
  let .ok prepared := Loader.prepare entries | return false
  match prepared.load 1 ⟨caller, []⟩ with
  | .error (.initialization 1 (.runtime actual)) final =>
    let some producer := final.cache.lookup 0 | return false
    let some (.builtin method) := producer.exports.lookup "saved" | return false
    let some target := (Lists.Value.builtin method).address? | return false
    let expected := match control.error with
      | none => actual == .frozen target
      | some error => failureMatches target error actual
    return expected && some method == control.method.bind (.list target) && final.cache.map Prod.fst == [0] &&
      final.runtime.heap[target]? == some ⟨.list [int 7], true⟩ &&
      final.runtime.heap.toList.contains ⟨.list [int 1], false⟩ &&
      final.runtime.heap.toList.contains ⟨.list [int 9], false⟩ == control.allocation &&
      final.runtime.iterators == caller.iterators
  | _ => return false

#guard frozenExtendClearControls.all frozenReached

-- Forged addresses distinguish operand type checking from the reached heap
-- read. These are internal controls for states ordinary source cannot produce.
private def extendError (state : State) (value : Lists.Value) (expected : Lists.Error) : Bool :=
  match Functions.Builtins.invoke (.listExtend 0) ⟨[value], []⟩ state with
  | .error error final =>
    error == expected && final.heap == state.heap && final.iterators == state.iterators
  | .ok .. => false

#guard
  let both : State := { heap := #[⟨.list [int 7], true⟩], iterators := [0] }
  let active := { both with heap := #[⟨.list [int 7], false⟩] }
  let idle := { active with iterators := [] }
  extendError both (int 9) (.builtinType (.listExtend 0) (int 9)) &&
    extendError both (.list 1) (.frozen 0) &&
    extendError active (.list 1) (.activeIteration 0) &&
    extendError idle (.list 1) (.danglingAddress 1)

public def appendIdentitySource :=
  "target=[]\na=target.append\nb=target.append\nout=1 if a == b else 0"

public def appendKeySource :=
  "target=[]\na=target.append\nb=target.append\nitems={a:11,b:22}\nout=items[a]+items[b]"

private def runtimeError (source : String) : Option Lists.Error := do
  let parsed ← (parseUtf8 source.toUTF8).toOption
  let .ok (.error (.runtime error) _) := parsed.run | none
  return error

#guard match runtimeError appendIdentitySource with
  | some (.comparisonType (.builtin (.listAppend left)) (.builtin (.listAppend right))) => left == right
  | _ => false

#guard match runtimeError "a=[].append\nout=[(a,)] == [(a,)]" with
  | some (.comparisonType (.builtin (.listAppend left)) (.builtin (.listAppend right))) => left == right
  | _ => false

#guard match runtimeError appendKeySource, runtimeError "a=[].append\nout={(a,):1}",
    runtimeError "a=[].append\nout=a in {}" with
  | some (.unhashableKey (.builtin (.listAppend _))), some (.unhashableKey (.tuple _)),
      some (.unhashableKey (.builtin (.listAppend _))) => true
  | _, _, _ => false

#guard ([.extend, .clear] : List Attribute).all fun selector =>
  let select := s!"a=[].{selector.name}\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin left) (.builtin right)), some (.unhashableKey (.tuple _)) =>
    left == right && left.name == selector.name
  | _, _ => false

public def dictionaryClearSource := "table={1:2}\ntable.clear()\nout=len(table)"

#guard match runUtf8 dictionaryClearSource.toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (int 0)
  | _ => false

#guard (parseUtf8 "xs=[]\nxs.sort()".toUTF8).isOk == false &&
  (parseUtf8 "xs=[]\nxs.append=0".toUTF8).isOk == false

end Silmaril.Languages.Starlark.Frontend.Module
