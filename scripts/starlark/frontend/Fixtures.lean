module

import Lean.Data.Json
import Silmaril.Languages.Starlark.Frontend.Module.ComprehensionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.ComprehensionChecks
import Silmaril.Languages.Starlark.Frontend.Module.DictionaryDisplayChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.DictionaryDisplayChecks
import Silmaril.Languages.Starlark.Frontend.Checks
meta import Silmaril.Languages.Starlark.Frontend.Checks
import Silmaril.Languages.Starlark.Frontend.Module.Checks
meta import Silmaril.Languages.Starlark.Frontend.Module.Checks
import Silmaril.Languages.Starlark.Frontend.Module.SpreadChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.SpreadChecks
import Silmaril.Languages.Starlark.Frontend.Module.ComputedCallChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.ComputedCallChecks
import Silmaril.Languages.Starlark.Frontend.Module.ReturnCallChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.ReturnCallChecks
import Silmaril.Languages.Starlark.Frontend.Module.AssignmentCallChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.AssignmentCallChecks
import Silmaril.Languages.Starlark.Frontend.Module.PatternAssignmentChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.PatternAssignmentChecks
import Silmaril.Languages.Starlark.Frontend.Module.GlobalPatternChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.GlobalPatternChecks
import Silmaril.Languages.Starlark.Frontend.Module.SubscriptAssignmentChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.SubscriptAssignmentChecks
import Silmaril.Languages.Starlark.Frontend.Module.CallStatementChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.CallStatementChecks
import Silmaril.Languages.Starlark.Frontend.Module.LogicalCallChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.LogicalCallChecks
import Silmaril.Languages.Starlark.Frontend.Module.ConditionalCallChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.ConditionalCallChecks
import Silmaril.Languages.Starlark.Frontend.Module.BranchCallChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.BranchCallChecks
import Silmaril.Languages.Starlark.Frontend.Module.ForChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.ForChecks
import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import Silmaril.Languages.Starlark.Frontend.Module.ListPopChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.ListPopChecks
import Silmaril.Languages.Starlark.Frontend.Module.ListInsertChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.ListInsertChecks
import Silmaril.Languages.Starlark.Frontend.Module.ListSearchChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.ListSearchChecks
import Silmaril.Languages.Starlark.Frontend.Module.StringAffixChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringAffixChecks
import Silmaril.Languages.Starlark.Frontend.Module.StringSearchChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringSearchChecks
import Silmaril.Languages.Starlark.Frontend.Module.StringCaseConversionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringCaseConversionChecks
import Silmaril.Languages.Starlark.Frontend.Module.StringCaseChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringCaseChecks
import Silmaril.Languages.Starlark.Frontend.Module.StringCharacterChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringCharacterChecks
import Silmaril.Languages.Starlark.Frontend.Module.StringIsSpaceChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringIsSpaceChecks
import Silmaril.Languages.Starlark.Frontend.Module.StringJoinChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringJoinChecks
import Silmaril.Languages.Starlark.Frontend.Module.StringPartitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringPartitionChecks
import Silmaril.Languages.Starlark.Frontend.Module.StringRemoveAffixChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringRemoveAffixChecks
import Silmaril.Languages.Starlark.Frontend.Module.StringReplaceChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringReplaceChecks
import Silmaril.Languages.Starlark.Frontend.Module.StringSplitChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringSplitChecks
import Silmaril.Languages.Starlark.Frontend.Module.StringSplitLinesChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringSplitLinesChecks
import Silmaril.Languages.Starlark.Frontend.Module.StringStripChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringStripChecks
import Silmaril.Languages.Starlark.Frontend.Module.DictionaryMethodChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.DictionaryMethodChecks
import Silmaril.Languages.Starlark.Frontend.Module.DictionarySnapshotChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.DictionarySnapshotChecks
import Silmaril.Languages.Starlark.Frontend.Module.DictionaryMutationChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.DictionaryMutationChecks
import Silmaril.Languages.Starlark.Frontend.Module.DictionaryUpdateChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.DictionaryUpdateChecks
import Silmaril.Languages.Starlark.Frontend.Module.ListDisplayChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.ListDisplayChecks
import Silmaril.Languages.Starlark.Frontend.Module.TupleDisplayChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.TupleDisplayChecks
import Silmaril.Languages.Starlark.Frontend.Module.Loader.Checks
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Checks
import Silmaril.Languages.Starlark.Frontend.Module.Loader.KeywordOnlyChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.KeywordOnlyChecks
import Silmaril.Languages.Starlark.Frontend.Module.Loader.PositionalCollectorChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.PositionalCollectorChecks
import Silmaril.Languages.Starlark.Frontend.Module.Loader.DefaultCallChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.DefaultCallChecks
import Silmaril.Languages.Starlark.Frontend.Module.Loader.KeywordCollectorChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.KeywordCollectorChecks
import Silmaril.Languages.Starlark.Frontend.Module.Loader.LiveSpreadChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.LiveSpreadChecks

open Lean Silmaril.Languages.Starlark.Frontend
open Silmaril.Languages.Starlark.Lists (DictSnapshot)
open Silmaril.Languages.Starlark.Frontend.Module
  (Observation controls spreadControls computedCallControls returnCallControls assignmentCallControls callStatementControls logicalCallControls
    conditionalCallControls branchCallControls branchSyntaxControls branchSpanSource branchTestSpans
    listDisplayControls listSyntaxControls listSpanSource listDisplaySpans
    dictionaryDisplayControls dictionaryDisplaySyntax
    comprehensionControls recursiveComprehensionControls placedOperandControls comprehensionStatementControls comprehensionDefaultControls
    comprehensionSyntax
    tupleDisplayControls tupleSyntaxControls tupleSpanSource tupleDisplaySpans forControls forSyntaxControls topLevelMixedFor
    MethodControl appendControls extendClearControls FrozenMethodControl frozenExtendClearControls dictionaryClearSource
    listPopControls frozenListPopControls listPopSimpleSource
    listInsertControls frozenListInsertControls
    listSearchControls frozenListRemoveControls frozenListIndexProducer frozenListIndexSource rangeListIndexSource
    stringAffixControls stringSearchControls stringCountControls stringPartitionControls partitionRawByteControl
    stringRemoveAffixControls removeAffixRawByteControl
    stringReplaceControls replaceSizeControl stringSplitControls splitSizeControl splitCapacityControl
    stringJoinControls joinSizeControl joinReleaseControl joinOuterGuardControl
    stringIsSpaceControls isSpaceInputLabel isSpaceInputs stringCharacterControls stringCaseControls stringCaseConversionControls
    caseConversionSizeControls caseConversionShrinkControl caseConversionInputLabel caseConversionInputs
    stringStripControls splitLinesLabel splitLinesInputs splitLinesOverLimit splitLinesControls splitLinesSizeControl
    appendProducerLabel appendProducer appendFrozenConsumer appendIdentitySource appendKeySource
    DictMethodControl FrozenDictControl dictionaryMethodControls frozenDictControls
    dictionaryMethodProducerLabel dictionaryDeepGetSource dictMutationVerb
    dictMutationControls frozenDictMutationControls emptyPopSource deepPopSource
    dictPopItemControls frozenDictPopItemControls frozenEmptyPopItemProducer frozenEmptyPopItemSource deepPopItemSource
    DictUpdateControl dictUpdateControls frozenDictUpdateControls
    snapshotControls snapshotViewSource snapshotProducerLabel snapshotProducer snapshotFrozenSource
    snapshotSelfProducer snapshotSelfSource
    patternAssignmentControls patternAssignmentSyntax globalPatternControls globalPatternSyntax
    PatternLoadControl patternProducerLabel patternProducer patternLoadControls patternLoadCollision
    StoreControl StoreResult subscriptControls frozenStoreControls addIndexControls frozenAddIndexControls
    comprehensionStoreControls comprehensionAugmentControls frozenComprehensionAugmentControls
    mixedPatternControls frozenMixedPatternControls
    comprehensionGeneratorStoreControls frozenComprehensionGeneratorStoreControls mixedForControls frozenMixedForControls
    indexedArithmeticControls frozenIndexedArithmeticControls
    nameAugmentControls frozenNameAugmentControls
    moduleIndexedControls loadedModuleIndexedControls numericAugmentControls loadedNumericAugmentControls
    numericAugmentProfileControls
    immutableAugmentControls immutableAugmentProfileControls frozenImmutableAugmentControls
    frozenImmutableLabel frozenImmutableSource
    subscriptReadControls subscriptReadProfileControls
    sliceReadControls sliceReadProfileControls sliceTargetControls
    comparisonControls comparisonProfileControls comparisonSyntaxControls
    stringRangeMembershipControls sequenceOrderingControls
    arithmeticExpressionControls arithmeticExpressionProfileControls
    sequenceArithmeticControls loadedSequenceArithmeticControls sequenceArithmeticProfileControls
    floatExpressionControls
    bitwiseExpressionControls
    dictionaryUnionControls loadedDictionaryUnionControls dictionaryUnionProfileControls
    frozenStoreLabel frozenStoreSource
    subscriptAssignmentSyntax)

private def moduleObservation (expected : Observation) : Json :=
  let (phase, want) := match expected with
    | .exportedInt value => ("publication", toString value)
    | .undefinedName name => ("validation", s!"undefined: {name}")
    | .missingArgument name => ("runtime", s!"missing 1 argument ({name})")
    | .multipleValues name => ("runtime", s!"multiple values for parameter {reprStr name}")
    | .duplicateKey name => ("runtime", s!"duplicate key: {reprStr name}")
    | .duplicateExplicitKeyword name => ("validation", s!"keyword argument {reprStr name} is repeated")
    | .requiredAfterDefault _ => ("validation", "required parameter may not follow optional")
    | .invalidStar => ("runtime", "argument after * must be iterable")
    | .invalidStarStar => ("runtime", "argument after ** must be a mapping")
    | .notIterable => ("runtime", "int value is not iterable")
    | .integerHasNoLength => ("runtime", "len: value of type int has no len")
    | .unpackArity expected supplied =>
      let quantity := if supplied < expected then "few" else "many"
      ("runtime", s!"too {quantity} values to unpack (got {supplied}, want {expected})")
    | .unpackInteger => ("runtime", "got int in sequence assignment")
    | .loopControlOutside keyword => ("validation", s!"{keyword} not in a loop")
    | .uninitializedGlobal name => ("runtime", s!"global variable {name} referenced before assignment")
    | .uninitializedLocal name => ("runtime", s!"local variable {name} referenced before assignment")
    | .bindingCollision name => ("validation", s!"cannot reassign global {name}")
  Json.mkObj [("phase", toJson phase), ("want", toJson want)]

private def spanCoordinates (spans : List Span) : Json :=
  toJson (spans.map fun span => [span.start.line, span.start.column, span.stop.line, span.stop.column])

private def loaderObservation (phase want marker wrapper : String) (sources : List (String × String))
    (requests : List String) (observations : List (String × Json) := []) : Json :=
  Json.mkObj ([("phase", toJson phase), ("want", toJson want), ("marker", toJson marker),
    ("wrapper", toJson wrapper), ("sources", Json.mkObj (sources.map fun (label, source) =>
      (label, toJson source))), ("requests", toJson requests)] ++
    observations)

private def loaderFixture (control : Silmaril.Languages.Starlark.Frontend.Module.Loader.Control) : Json :=
  let label := Silmaril.Languages.Starlark.Frontend.Module.Loader.label
  let producer := Silmaril.Languages.Starlark.Frontend.Module.Loader.producer
  let (phase, want, marker) := match control.expected with
    | .exportedInt value | .wrapperExportedInt value => ("publication", toString value, "")
    | .missingExport name => ("runtime", s!"name {name} not found in module {label}", "")
    | .wrapperArgumentError name => ("runtime", s!"missing 1 argument ({name})", "")
    | .lateLoad => ("runtime", s!"name absent not found in module {label}", "99")
    | .privateImport name => ("validation", s!"names with leading underscores are not exported: {name}", "")
    | .emptyLoad => ("parse", "load statement must import at least 1 symbol", "")
    | .loadInFunction => ("validation", "load statement within a function", "")
  let wrapper := match control.expected with
    | .wrapperExportedInt _ => "relay"
    | _ => ""
  let loader := loaderObservation phase want marker wrapper [(label, producer)] [label]
  Json.mkObj [("name", toJson control.name), ("source", toJson control.source),
    ("accepts", toJson (phase != "parse")), ("loader", loader)]

open Silmaril.Languages.Starlark.Frontend.Module.Loader
  (KeywordControl HeaderControl keywordProducerLabel keywordWrapperLabel keywordProducer keywordWrapper
    keywordOnlyControls headerControls headerSpanSource headerFormalSpans requiredOnlySource
    requiredOnlyWrapper requiredOnlyControls requiredOnlyFormalSpans
    CollectorControl collectorProducerLabel collectorWrapperLabel collectorProducer collectorWrapper
    collectorControls collectorHeaderControls collectorModuleControls collectorFormalSpans
    defaultProducerLabel defaultWrapperLabel defaultProducer tracedDefaultProducer defaultWrapper comprehensionDefaultWrapper failingDefaultWrapper
    defaultConsumer failingDefaultConsumer defaultHeaderSource defaultFormalSpans defaultCallHeaderControls
    KwargsControl kwargsProducerLabel kwargsWrapperLabel kwargsProducer kwargsWrapper
    kwargsControls kwargsHeaderControls kwargsModuleControls kwargsFormalSpans
    LiveSpreadControl liveSpreadControls spreadProducer spreadWrapperLabel spreadProducerLabel)

private def keywordLoaderFixture (wrapper : String) (control : KeywordControl) : Json :=
  let (phase, want) := match control.expected with
    | .exported value => ("publication", toString value)
    | .missing name => ("runtime", s!"missing 1 argument ({name})")
    | .positionalOverflow capacity count => ("runtime", s!"{capacity} positional argument ({count} given)")
  let loader := loaderObservation phase want "" ""
    [(keywordProducerLabel, keywordProducer), (keywordWrapperLabel, wrapper)]
    [keywordWrapperLabel, keywordProducerLabel]
  Json.mkObj [("name", toJson control.name), ("source", toJson control.source),
    ("accepts", toJson true), ("loader", loader)]

private def tupleText (values : List Int) : String :=
  "(" ++ String.intercalate ", " (values.map toString) ++ (if values.length = 1 then ",)" else ")")

private def collectorLoaderFixture (control : CollectorControl) : Json :=
  let (phase, want, tuple) := match control.expected with
    | .packed base quota surplus =>
      ("publication", s!"({base}, {quota}, {tupleText surplus})", some (Json.mkObj []))
    | .alias =>
      ("publication", "([31], 22, [31])",
        some (Json.mkObj [("aliasName", toJson "_item"), ("aliasPositions", toJson ([0, 2] : List Nat))]))
    | .missingKeyword => ("runtime", "missing 1 argument (ready)", none)
  let loader := loaderObservation phase want "" ""
    [(collectorProducerLabel, collectorProducer), (collectorWrapperLabel, collectorWrapper)]
    [collectorWrapperLabel, collectorProducerLabel] (tuple.toList.map fun value => ("tuple", value))
  Json.mkObj [("name", toJson control.name), ("source", toJson control.source),
    ("accepts", toJson true), ("loader", loader)]

private def defaultLoaderFixture (name : String) (fail trace : Bool) (wrapperOverride : Option String := none) : Json :=
  let (phase, want, wrapper, consumer, published) := if fail then
    ("runtime", "missing 1 argument (required)", failingDefaultWrapper, failingDefaultConsumer, [defaultProducerLabel])
  else
    ("publication", "([11], [11], [22], [22], [99], [88])",
      defaultWrapper, defaultConsumer, [defaultProducerLabel, defaultWrapperLabel])
  let aliases := if fail then [] else
    [("tuple", Json.mkObj [("sharedLists", toJson ([[0, 1], [2, 3]] : List (List Nat)))])]
  let effects := if trace then [("prints", toJson (["11", "22"] : List String))] else []
  let producer := if trace then tracedDefaultProducer else defaultProducer
  let loader := loaderObservation phase want "" ""
    [(defaultProducerLabel, producer), (defaultWrapperLabel, wrapperOverride.getD wrapper)]
    [defaultWrapperLabel, defaultProducerLabel] ([("published", toJson published)] ++ aliases ++ effects)
  Json.mkObj [("name", toJson name), ("source", toJson consumer), ("accepts", toJson true), ("loader", loader)]

private def kwargsLoaderFixture (control : KwargsControl) (preloaded : Bool) : Json :=
  let (phase, want, tuple) := match control.expected with
    | .empty base quota => ("publication", (s!"({base}, False, {quota}, (), " ++ "{})"), some (Json.mkObj []))
    | .packed => ("publication",
      "(3, True, 7, (8, [31]), {\"z\": [31], \"rest\": [31], \"kw\": [31], \"a\": 9})",
      some (Json.mkObj [("aliasName", toJson "item"),
        ("dictAlias", Json.mkObj [("position", toJson (4 : Nat)), ("keys", toJson ["z", "rest", "kw"])])]))
    | .overlap key => ("runtime", s!"multiple values for parameter {reprStr key}", none)
    | .missing => ("runtime", "missing 1 argument (ready)", none)
  let labels := [kwargsWrapperLabel, kwargsProducerLabel]
  let requests := if preloaded then labels ++ [kwargsWrapperLabel] else labels
  let preload := if preloaded then [("preload", toJson kwargsWrapperLabel)] else []
  let loader := loaderObservation phase want "" ""
    [(kwargsProducerLabel, kwargsProducer), (kwargsWrapperLabel, kwargsWrapper)] requests
    ([("published", toJson labels.reverse)] ++ preload ++ tuple.toList.map fun value => ("tuple", value))
  Json.mkObj [("name", toJson (control.name ++ if preloaded then "-preloaded" else "-cold")),
    ("source", toJson control.source), ("accepts", toJson true), ("loader", loader)]

private def liveSpreadLoaderFixture (control : LiveSpreadControl) (preloaded : Bool) : Json :=
  let (phase, want, aliases) := match control.expected with
    | .shared => ("publication", "[88]", [("listAlias", toJson "item")])
    | .overlap => ("runtime", "multiple values for parameter \"other\"", [])
    | .mappingFirst => ("runtime", "argument after ** must be a mapping", [])
    | .starOperand => ("runtime", "global variable xs referenced before assignment", [])
    | .mappingOperand => ("runtime", "global variable kw referenced before assignment", [])
  let labels := [spreadWrapperLabel, spreadProducerLabel]
  let requests := if preloaded then labels ++ [spreadWrapperLabel] else labels
  let preload := if preloaded then [("preload", toJson spreadWrapperLabel)] else []
  let loader := loaderObservation phase want "" ""
    [(spreadProducerLabel, spreadProducer), (spreadWrapperLabel, control.wrapper)] requests
    (("published", toJson labels.reverse) :: preload ++ aliases)
  Json.mkObj [("name", toJson (control.name ++ if preloaded then "-preloaded" else "-cold")),
    ("source", toJson control.source), ("accepts", toJson true), ("loader", loader)]

private def patternLoadFixture (control : PatternLoadControl) (preloaded : Bool) : Json :=
  let (phase, want, marker, wrapper, extras) := match control.expected with
    | .shared => ("publication", "[[7]]", "", "pack", [("listAlias", toJson "alias")])
    | .nestedFailure => ("runtime", "too few values to unpack (got 1, want 2)", "1", "", [])
  let requests := if preloaded then [patternProducerLabel, patternProducerLabel] else [patternProducerLabel]
  let preload := if preloaded then [("preload", toJson patternProducerLabel)] else []
  let loader := loaderObservation phase want marker wrapper [(patternProducerLabel, patternProducer)] requests
    (("published", toJson [patternProducerLabel]) :: preload ++ extras)
  Json.mkObj [("name", toJson (control.name ++ if preloaded then "-preloaded" else "-cold")),
    ("source", toJson control.source), ("accepts", toJson true), ("loader", loader)]

private def patternLoadCollisionFixture : Json :=
  Json.mkObj [("name", toJson "module-pattern-load-alias-collision"),
    ("source", toJson patternLoadCollision), ("accepts", toJson true),
    ("module", Json.mkObj [("phase", toJson "validation"), ("want", toJson "cannot reassign local imported")])]

private def storeExpected : StoreResult → String × String
  | .published value => ("publication", toString value)
  | .publishedFloat _ => ("publication", "")
  | .operandFailure => ("runtime", "len: value of type int has no len")
  | .invalidReceiver => ("runtime", "int value does not support item assignment")
  | .indexType => ("runtime", "got list, want int")
  | .unhashableKey => ("runtime", "unhashable type: list")
  | .bounds index 0 => ("runtime", s!"index {index} out of range")
  | .bounds index _ => ("runtime", s!"list index {index} out of range")
  | .unpackArity want got =>
    let quantity := if got < want then "few" else "many"
    ("runtime", s!"too {quantity} values to unpack (got {got}, want {want})")
  | .sliceTarget => ("runtime", "invalid slice operand dict")
  | .sliceStartType => ("runtime", "invalid start index: got bool, want int")
  | .sliceStopType => ("runtime", "invalid end index: got bool, want int")
  | .sliceStrideType => ("runtime", "invalid slice step: got bool, want int")
  | .zeroSliceStride => ("runtime", "zero is not a valid slice step")
  | .mixedOrder => ("runtime", "int < bool not implemented")
  | .listTupleOrder => ("runtime", "list < tuple not implemented")
  | .dictionaryOrder => ("runtime", "dict < dict not implemented")
  | .comparisonDepth => ("runtime", "comparison exceeded maximum recursion depth")
  | .scalarMembershipTarget => ("runtime", "unknown binary op: int in int")
  | .stringMembershipNeedle => ("runtime", "'in <string>' requires string as left operand, not int")
  | .rangeMembershipNeedle => ("runtime", "'in <range>' requires integer as left operand, not bool")
  | .missingKey key => ("runtime", s!"key {reprStr key} not in dict")
  | .additionFailure _ => ("runtime", "unknown binary op: int + bool")
  | .unboundLocal name => ("runtime", s!"local variable {name} referenced before assignment")
  | .zeroDivisor .mod => ("runtime", "integer modulo by zero")
  | .zeroDivisor _ => ("runtime", "floored division by zero")
  | .expressionArithmetic _ diagnostic | .augmentedArithmetic _ diagnostic => ("runtime", diagnostic)
  | .repeatCountOutOfRange count => ("runtime", s!"repeat count {count} too large")
  | .sequenceSizeLimit _ => ("runtime", "excessive repeat")
  | .listSubtraction => ("runtime", "unknown binary op: list - int")
  | .dictionaryUnionType => ("runtime", "unknown binary op: dict | int")
  | .immutableTuple => ("runtime", "tuple value does not support item assignment")
  | .guarded frozen => ("runtime", if frozen then "frozen" else "during iteration")
  | .guardedValue true => ("runtime", "cannot apply += to frozen list")
  | .guardedValue false => ("runtime", "cannot apply += to list during iteration")

private def floatEncoding (bits : UInt64) : String :=
  match Silmaril.Languages.Starlark.Binary64.decode bits with
  | .nan => "nan"
  | _ => toString bits.toNat

private def storeObservation (control : StoreControl) : Json :=
  let trace := control.events.foldl (fun prior marker => s!"({prior}, {marker})") "0"
  let list (values : List String) := "[" ++ String.intercalate ", " values ++ "]"
  let dict {α : Type} (render : α → String) (entries : List (String × α)) :=
    "{" ++ String.intercalate ", " (entries.map fun (key, value) => s!"{reprStr key}: {render value}") ++ "}"
  let item := Sum.elim (toString : Int → String) (reprStr : String → String)
  let number := Sum.elim (toString : Int → String) (fun bits => s!"float({floatEncoding bits})")
  let (contents, valueAlias, numeric) := match control.target with
    | .list values => (list (values.map toString), false, false)
    | .dict entries => (dict toString entries, false, false)
    | .numericList values => (list (values.map number), false, true)
    | .numericDict entries => (dict number entries, false, true)
    | .listValue values => ("[" ++ list (values.map item) ++ "]", true, false)
    | .dictValue key values => ("{" ++ reprStr key ++ ": " ++ list (values.map item) ++ "}", true, false)
    | .sequenceContents text => (text, false, false)
  Json.mkObj [("trace", toJson ("[" ++ trace ++ "]")), ("contents", toJson contents),
    ("released", toJson control.released), ("valueAlias", toJson valueAlias), ("numeric", toJson numeric)]

private def storeResultFields (expected : StoreResult) : List (String × Json) :=
  match expected with
  | .publishedFloat bits => [("floatBits", toJson (floatEncoding bits))]
  | _ => []

private def simpleStoreFixture (control : StoreControl) : Json :=
  let (phase, want) := storeExpected control.expected
  Json.mkObj [("name", toJson control.name), ("source", toJson control.source), ("accepts", toJson true),
    ("module", Json.mkObj ([("phase", toJson phase), ("want", toJson want), ("store", storeObservation control)] ++
      storeResultFields control.expected))]

private def frozenStoreFixtureWith (label producer : String) (control : StoreControl) (preload : Bool := false) : Json :=
  let (phase, want) := storeExpected control.expected
  let requests := if preload then [label, label] else [label]
  let loader := loaderObservation phase want "" "" [(label, producer)] requests
    ([("published", toJson [label]), ("store", storeObservation control),
      ("preload", toJson (if preload then label else ""))] ++ storeResultFields control.expected)
  let name := if preload then control.name ++ "-preloaded" else control.name
  Json.mkObj [("name", toJson name), ("source", toJson control.source), ("accepts", toJson true),
    ("loader", loader)]

private def frozenStoreFixture (control : StoreControl) (preload : Bool := false) : Json :=
  frozenStoreFixtureWith frozenStoreLabel frozenStoreSource control preload

private def headerFixture (control : HeaderControl) : Json :=
  let fields := [("name", toJson control.name), ("source", toJson control.source),
    ("accepts", toJson control.goAccepts)]
  match control.goValidationError with
  | none => Json.mkObj fields
  | some message => Json.mkObj (fields ++ [("module",
      Json.mkObj [("phase", toJson "validation"), ("want", toJson message)])])

private def methodFixtureWith (extra : List (String × Json)) (control : MethodControl)
    (probeRelease : Bool := false) : Json :=
  let (phase, want) := match control.expected with
    | .ok value => ("publication", toString value)
    | .error error => ("runtime", error.goMessage)
  let target := "[" ++ String.intercalate ", " (control.target.map toString) ++ "]"
  let events := toJson s!"[{control.effects}]"
  let reached := if probeRelease then
    ("store", Json.mkObj [("trace", events), ("contents", toJson target), ("released", toJson true)])
  else
    ("bindings", Json.mkObj [("target", toJson target), ("alias", toJson target)])
  Json.mkObj [("name", toJson control.name), ("source", toJson control.source), ("accepts", toJson true),
    ("module", Json.mkObj ([("phase", toJson phase), ("want", toJson want),
      reached, ("events", events)] ++ extra))]

private def methodFixture (control : MethodControl) : Json := methodFixtureWith [] control

private def stringInputsFixture (label : String) (inputs : List (String × String))
    (control : MethodControl) : Json :=
  methodFixtureWith [("stringLoads", Json.mkObj [(label,
    Json.mkObj (inputs.map fun (name, value) => (name, toJson value)))])] control

private def appendFrozenFixture : Json :=
  let loader := loaderObservation "runtime" "cannot append to frozen list" "" ""
    [(appendProducerLabel, appendProducer)] [appendProducerLabel]
    [("published", toJson [appendProducerLabel])]
  Json.mkObj [("name", toJson "append-frozen-through-bound-export"), ("source", toJson appendFrozenConsumer),
    ("accepts", toJson true), ("loader", loader)]

private def frozenMethodFixture (control : FrozenMethodControl) : Json :=
  let loader := loaderObservation "runtime" control.goMessage "" ""
    [(appendProducerLabel, control.producer)] [appendProducerLabel]
    [("published", toJson [appendProducerLabel]), ("events", toJson "[1]")]
  Json.mkObj [("name", toJson control.name), ("source", toJson control.source),
    ("accepts", toJson true), ("loader", loader)]

private def dictMethodFixture (control : DictMethodControl) : Json :=
  let (phase, want) := match control.expected with
    | .ok value => ("publication", toString value)
    | .error error => ("runtime", error.goMessage)
  let rows := control.entries.map fun (key, value) => s!"{key}: {value}"
  let target := "{" ++ String.intercalate ", " rows ++ "}"
  let bindings := Json.mkObj [("target", toJson target), ("alias", toJson target)]
  Json.mkObj [("name", toJson control.name), ("source", toJson control.source), ("accepts", toJson true),
    ("module", Json.mkObj [("phase", toJson phase), ("want", toJson want),
      ("bindings", bindings), ("events", toJson s!"[{control.effects}]")])]

private def frozenDictFixture (control : FrozenDictControl) : Json :=
  let (phase, want, observations) := match control.expected with
    | .published value => ("publication", toString value, [])
    | .frozen selector =>
      ("runtime", s!"cannot {dictMutationVerb selector} frozen hash table", [("events", toJson "[1]")])
    | .rejected failure => ("runtime", failure.goMessage, [("events", toJson "[1]")])
  let label := dictionaryMethodProducerLabel
  let loader := loaderObservation phase want "" "" [(label, control.producer)] [label]
    ([("published", toJson [label])] ++ observations)
  Json.mkObj [("name", toJson control.name), ("source", toJson control.source),
    ("accepts", toJson true), ("loader", loader)]

private def dictUpdateFixture (control : DictUpdateControl) : Json :=
  let (phase, want) := match control.expected with
    | .ok value => ("publication", toString value)
    | .error error => ("runtime", error.goMessage)
  let rows := control.entries.map fun (key, value) =>
    let shown := match key with | .inl n => toString n | .inr text => (toJson text).compress
    s!"{shown}: {value}"
  let target := "{" ++ String.intercalate ", " rows ++ "}"
  Json.mkObj [("name", toJson control.name), ("source", toJson control.source), ("accepts", toJson true),
    ("module", Json.mkObj [("phase", toJson phase), ("want", toJson want),
      ("bindings", Json.mkObj [("target", toJson target), ("alias", toJson target)]),
      ("events", toJson s!"[{control.effects}]")])]

private def deepDictGetFixture : Json :=
  Json.mkObj [("name", toJson "go-dict-get-deep-candidate"), ("source", toJson dictionaryDeepGetSource),
    ("accepts", toJson true), ("module", Json.mkObj [("phase", toJson "runtime"),
      ("want", toJson "comparison exceeded maximum recursion depth")])]

private def methodGoOnly (name source : String) (value : Int) : Json :=
  Json.mkObj [("name", toJson name), ("source", toJson source), ("accepts", toJson true),
    ("module", moduleObservation (.exportedInt value))]

private def frozenSnapshotFixture (kind : DictSnapshot) : Json :=
  let label := snapshotProducerLabel
  let loader := loaderObservation "publication" "3" "" "run" [(label, snapshotProducer kind)] [label]
    [("published", toJson [label])]
  Json.mkObj [("name", toJson s!"dict-snapshot-frozen-{kind.name}"), ("source", toJson snapshotFrozenSource),
    ("accepts", toJson true), ("loader", loader)]

private def frozenSnapshotSelfFixture : Json :=
  let label := snapshotProducerLabel
  let loader := loaderObservation "runtime" "cannot clear frozen hash table" "" ""
    [(label, snapshotSelfProducer)] [label] [("published", toJson [label])]
  Json.mkObj [("name", toJson "dict-snapshot-items-freezes-receiver"), ("source", toJson snapshotSelfSource),
    ("accepts", toJson true), ("loader", loader)]

public def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "expected one fixture output path")
  let entries := fixtures.toArray.map fun fixture => Json.mkObj
    [("name", toJson fixture.name), ("source", toJson fixture.source),
     ("accepts", toJson fixture.goAccepts)]
  let moduleControls := controls ++ globalPatternControls ++ spreadControls ++ computedCallControls ++
    returnCallControls ++ assignmentCallControls ++ patternAssignmentControls ++ callStatementControls ++ logicalCallControls ++
      conditionalCallControls ++ branchCallControls ++ forControls ++ listDisplayControls ++ tupleDisplayControls ++
      collectorModuleControls ++ kwargsModuleControls
  let modules := moduleControls.toArray.map fun control =>
    Json.mkObj [("name", toJson control.name), ("source", toJson control.source),
      ("accepts", toJson true), ("module", moduleObservation control.expected)]
  let stores := subscriptControls ++ addIndexControls ++ indexedArithmeticControls ++ nameAugmentControls ++
    moduleIndexedControls ++ subscriptReadControls ++ sliceReadControls ++ comparisonControls ++
    stringRangeMembershipControls ++ sequenceOrderingControls ++ arithmeticExpressionControls ++ bitwiseExpressionControls ++
    floatExpressionControls ++ numericAugmentControls ++ sequenceArithmeticControls ++ dictionaryUnionControls ++
    immutableAugmentControls ++ comprehensionStoreControls ++ comprehensionAugmentControls ++ mixedPatternControls ++
    comprehensionGeneratorStoreControls ++ mixedForControls
  let profiles := subscriptReadProfileControls ++ sliceReadProfileControls ++ comparisonProfileControls ++
    arithmeticExpressionProfileControls ++ numericAugmentProfileControls ++
    sequenceArithmeticProfileControls ++ dictionaryUnionProfileControls ++ immutableAugmentProfileControls
  let profileFixtures := profiles.toArray.map fun (name, source, phase, want) =>
    Json.mkObj [("name", toJson name), ("source", toJson source), ("accepts", toJson true),
      ("module", Json.mkObj [("phase", toJson phase), ("want", toJson want)])]
  let sliceTargets := sliceTargetControls.toArray.map fun (name, source) =>
    Json.mkObj [("name", toJson name), ("source", toJson source), ("accepts", toJson true),
      ("module", Json.mkObj [("phase", toJson "validation"), ("want", toJson "can't assign to sliceexpr")])]
  let modules := modules.push patternLoadCollisionFixture ++ stores.toArray.map simpleStoreFixture ++
    profileFixtures ++ sliceTargets
  let modules := modules.push (Json.mkObj [("name", toJson "mixed-for-top-level-validation"),
    ("source", toJson topLevelMixedFor), ("accepts", toJson true),
    ("module", Json.mkObj [("phase", toJson "validation"), ("want", toJson "for loop not within a function")])])
  let modules := modules ++ (dictionaryDisplayControls ++ comprehensionControls ++
      recursiveComprehensionControls ++ placedOperandControls).toArray.map
      fun (name, source, phase, want, events) =>
    Json.mkObj [("name", toJson name), ("source", toJson source), ("accepts", toJson true),
      ("module", Json.mkObj
        [("phase", toJson phase), ("want", toJson want),
          ("events", toJson (if events.isEmpty then "" else "[" ++ events ++ "]"))])]
  let modules := modules ++ (comprehensionStatementControls ++ comprehensionDefaultControls).toArray.map
    fun (name, source, phase, want, events, bindings) =>
      Json.mkObj [("name", toJson name), ("source", toJson source), ("accepts", toJson true),
        ("module", Json.mkObj [("phase", toJson phase), ("want", toJson want), ("events", toJson ("[" ++ events ++ "]")),
          ("bindings", Json.mkObj (bindings.map fun (key, value) => (key, toJson (value.map toString))))])]
  let frozenStores :=
    frozenStoreControls ++ frozenAddIndexControls ++ frozenIndexedArithmeticControls ++ frozenNameAugmentControls ++
    frozenComprehensionAugmentControls ++ frozenMixedPatternControls ++ frozenComprehensionGeneratorStoreControls ++
    frozenMixedForControls
  let loaders := Silmaril.Languages.Starlark.Frontend.Module.Loader.controls.toArray.map loaderFixture ++
    keywordOnlyControls.toArray.map (keywordLoaderFixture keywordWrapper) ++
    requiredOnlyControls.toArray.map (keywordLoaderFixture requiredOnlyWrapper) ++
    collectorControls.toArray.map collectorLoaderFixture ++ #[
      defaultLoaderFixture "imported-default-call-reuse-and-override" false false,
      defaultLoaderFixture "imported-comprehension-default-reuse-and-override" false false
        (some comprehensionDefaultWrapper),
      defaultLoaderFixture "imported-default-call-failure-preempts-publication" true false,
      defaultLoaderFixture "go-default-call-effects-once-in-source-order" false true,
      defaultLoaderFixture "go-default-call-failure-retains-prefix-effects" true true] ++
    kwargsControls.toArray.flatMap (fun control => #[kwargsLoaderFixture control false, kwargsLoaderFixture control true]) ++
    liveSpreadControls.toArray.flatMap (fun control => #[liveSpreadLoaderFixture control false, liveSpreadLoaderFixture control true]) ++
    patternLoadControls.toArray.flatMap (fun control => #[patternLoadFixture control false, patternLoadFixture control true]) ++
    frozenStores.toArray.map (fun control => frozenStoreFixture control) ++
    frozenImmutableAugmentControls.toArray.map (fun control =>
      frozenStoreFixtureWith frozenImmutableLabel frozenImmutableSource control) ++
    (loadedModuleIndexedControls ++ loadedNumericAugmentControls ++ loadedSequenceArithmeticControls ++
      loadedDictionaryUnionControls).toArray.flatMap
      (fun control => #[frozenStoreFixture control, frozenStoreFixture control true])
  let moduleSyntax := (branchSyntaxControls.map fun (name, source, _, accepts) => (name, source, accepts)) ++
    ((listSyntaxControls ++ tupleSyntaxControls ++ dictionaryDisplaySyntax).map fun (name, source, _, accepts) =>
      (name, source, accepts))
  let moduleSyntax := moduleSyntax ++ comprehensionSyntax.map fun (name, source, _, accepts) => (name, source, accepts)
  let moduleSyntax := moduleSyntax ++ forSyntaxControls.map fun (name, source, _, accepts) => (name, source, accepts)
  let patternSyntax := (patternAssignmentSyntax ++ globalPatternSyntax ++ subscriptAssignmentSyntax).map fun (name, source, accepts, _) =>
    (name, source, accepts)
  let moduleSyntax := (moduleSyntax ++ patternSyntax).toArray.map
    fun (name, source, accepts) =>
      Json.mkObj [("name", toJson name), ("source", toJson source), ("accepts", toJson accepts)]
  let moduleSyntax := moduleSyntax ++ comparisonSyntaxControls.toArray.map fun (name, source) =>
    Json.mkObj [("name", toJson name), ("source", toJson source), ("accepts", toJson false)]
  let branchSpans := Json.mkObj [("name", toJson "utf8-branch-test-spans"),
    ("source", toJson branchSpanSource), ("accepts", toJson true),
    ("branchTests", spanCoordinates branchTestSpans)]
  let listSpans := Json.mkObj [("name", toJson "utf8-list-display-spans"),
    ("source", toJson listSpanSource), ("accepts", toJson true),
    ("listDisplays", spanCoordinates listDisplaySpans)]
  let tupleSpans := Json.mkObj [("name", toJson "utf8-tuple-display-spans"),
    ("source", toJson tupleSpanSource), ("accepts", toJson true),
    ("tupleDisplays", spanCoordinates tupleDisplaySpans)]
  let headerSpans := Json.mkObj [("name", toJson "utf8-keyword-only-formal-spans"),
    ("source", toJson headerSpanSource), ("accepts", toJson true),
    ("headerFormals", spanCoordinates headerFormalSpans)]
  let requiredOnlySpans := Json.mkObj [("name", toJson "utf8-required-only-formal-spans"),
    ("source", toJson requiredOnlyWrapper), ("accepts", toJson true),
    ("headerFormals", spanCoordinates requiredOnlyFormalSpans)]
  let collectorSpans := Json.mkObj [("name", toJson "utf8-collector-formal-spans"),
    ("source", toJson collectorWrapper), ("accepts", toJson true),
    ("headerFormals", spanCoordinates collectorFormalSpans)]
  let defaultSpans := Json.mkObj [("name", toJson "utf8-call-default-formal-spans"),
    ("source", toJson defaultHeaderSource), ("accepts", toJson true),
    ("headerFormals", spanCoordinates defaultFormalSpans)]
  let kwargsSpans := Json.mkObj [("name", toJson "utf8-kwargs-formal-spans"),
    ("source", toJson kwargsWrapper), ("accepts", toJson true),
    ("headerFormals", spanCoordinates kwargsFormalSpans)]
  let requiredOnly := Json.mkObj [("name", toJson "required-only-bare-star-without-positionals"),
    ("source", toJson requiredOnlySource), ("accepts", toJson true),
    ("module", moduleObservation (.exportedInt 7))]
  let methods := (appendControls ++ extendClearControls ++ listPopControls ++ listInsertControls).toArray.map
    methodFixture ++
    (frozenExtendClearControls ++ frozenListPopControls ++ frozenListInsertControls).toArray.map frozenMethodFixture ++ #[
      methodGoOnly "list-pop-direct-singleton" listPopSimpleSource 7,
    appendFrozenFixture,
    methodGoOnly "go-bound-append-fresh-identity" appendIdentitySource 0,
    methodGoOnly "go-bound-append-fresh-keys" appendKeySource 33,
    methodGoOnly "go-bound-dictionary-clear" dictionaryClearSource 0]
  let listSearches := listSearchControls.toArray.map methodFixture ++
    frozenListRemoveControls.toArray.map frozenMethodFixture ++ #[
      methodGoOnly "go-list-index-range-equality" rangeListIndexSource 0,
      Json.mkObj [("name", toJson "list-index-frozen-read"), ("source", toJson frozenListIndexSource),
        ("accepts", toJson true), ("loader", loaderObservation "publication" "1" "" ""
          [(appendProducerLabel, frozenListIndexProducer)] [appendProducerLabel]
          [("published", toJson [appendProducerLabel])])]]
  let stringMethods := (stringAffixControls ++ stringSearchControls ++ stringCountControls).toArray.map methodFixture
  let partitions := stringPartitionControls.toArray.map methodFixture ++
    #[methodFixture { partitionRawByteControl with expected := .ok 3, effects := 12 }]
  let affixRemovals := stringRemoveAffixControls.toArray.map methodFixture ++
    #[methodFixture { removeAffixRawByteControl with expected := .ok 3 }]
  let replacements := stringReplaceControls.toArray.map methodFixture ++
    #[methodFixture { replaceSizeControl with expected := .ok 65538 }]
  let splits := stringSplitControls.toArray.map methodFixture ++
    #[methodFixture { splitSizeControl with expected := .ok 65537 },
      Json.mkObj [("name", toJson splitCapacityControl.name), ("source", toJson splitCapacityControl.source),
        ("accepts", toJson true)]]
  let strips := stringStripControls.toArray.map methodFixture
  let joins := stringJoinControls.toArray.map methodFixture ++
    #[methodFixture { joinSizeControl with expected := .ok 65537 },
      methodFixtureWith [] joinReleaseControl true, methodFixtureWith [] joinOuterGuardControl true]
  let lineSplits := splitLinesControls.toArray.map (stringInputsFixture splitLinesLabel splitLinesInputs) ++
    #[stringInputsFixture splitLinesLabel splitLinesOverLimit { splitLinesSizeControl with expected := .ok 65537 }]
  let spaces := stringIsSpaceControls.toArray.map (stringInputsFixture isSpaceInputLabel isSpaceInputs)
  let characterClasses := stringCharacterControls.toArray.map methodFixture
  let casePredicates := stringCaseControls.toArray.map methodFixture
  let caseConversions := stringCaseConversionControls.toArray.map methodFixture ++
    (caseConversionSizeControls.toArray.map fun control => methodFixture { control with expected := .ok 7 }) ++
    #[stringInputsFixture caseConversionInputLabel caseConversionInputs caseConversionShrinkControl]
  let dictionaries := dictionaryMethodControls.toArray.map dictMethodFixture ++
    frozenDictControls.toArray.map frozenDictFixture ++ #[deepDictGetFixture]
  let snapshots := snapshotControls.toArray.map dictMethodFixture ++
    (#[.keys, .values, .items] : Array DictSnapshot).map frozenSnapshotFixture ++ #[
      frozenSnapshotSelfFixture, methodGoOnly "dict-snapshot-versus-python-views" snapshotViewSource 222]
  let mutations := dictMutationControls.toArray.map dictMethodFixture ++
    frozenDictMutationControls.toArray.map frozenDictFixture ++ #[
      methodGoOnly "go-dict-pop-uninitialized-skips-hash" emptyPopSource 42,
      Json.mkObj [("name", toJson "go-dict-pop-deep-candidate"), ("source", toJson deepPopSource),
        ("accepts", toJson true), ("module", Json.mkObj [("phase", toJson "runtime"),
          ("want", toJson "comparison exceeded maximum recursion depth")])]]
  let popItems := dictPopItemControls.toArray.map dictMethodFixture ++
    frozenDictPopItemControls.toArray.map frozenDictFixture ++ #[
      Json.mkObj [("name", toJson "dict-popitem-empty-before-frozen-guard"),
        ("source", toJson frozenEmptyPopItemSource), ("accepts", toJson true),
        ("loader", loaderObservation "runtime" "popitem: empty dict" "" ""
          [(dictionaryMethodProducerLabel, frozenEmptyPopItemProducer)] [dictionaryMethodProducerLabel]
          [("published", toJson [dictionaryMethodProducerLabel]), ("events", toJson "[1]")])],
      Json.mkObj [("name", toJson "go-dict-popitem-deep-candidate"), ("source", toJson deepPopItemSource),
        ("accepts", toJson true), ("module", Json.mkObj [("phase", toJson "runtime"),
          ("want", toJson "comparison exceeded maximum recursion depth")])]]
  let updates := dictUpdateControls.toArray.map dictUpdateFixture ++ frozenDictUpdateControls.toArray.map frozenDictFixture
  IO.FS.writeFile output
    (Json.arr (entries ++ modules ++ loaders ++ moduleSyntax ++ methods ++ listSearches ++ stringMethods ++ partitions ++
      affixRemovals ++ replacements ++ splits ++ strips ++ lineSplits ++ joins ++ spaces ++ characterClasses ++ casePredicates ++ caseConversions ++ dictionaries ++ snapshots ++ mutations ++
      popItems ++ updates ++
      (headerControls ++ collectorHeaderControls ++ defaultCallHeaderControls ++ kwargsHeaderControls).toArray.map headerFixture ++
      #[branchSpans, listSpans, tupleSpans, headerSpans, requiredOnlySpans, collectorSpans, defaultSpans,
        kwargsSpans, requiredOnly])).compress
