module

public import Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Checks
import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
import Silmaril.Languages.Starlark.Functions.AugmentedSequence.Thms
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Modules (globalSlot)
open Lists (State)

public inductive StoreResult where
  | published (value : Int)
  | publishedFloat (bits : UInt64)
  | operandFailure | invalidReceiver | indexType | unhashableKey
  | bounds (index : Int) (length : Nat)
  | unpackArity (want got : Nat)
  | sliceTarget | sliceStartType | sliceStopType | sliceStrideType | zeroSliceStride
  | mixedOrder | scalarMembershipTarget
  | listTupleOrder | dictionaryOrder | comparisonDepth
  | stringMembershipNeedle | rangeMembershipNeedle
  | missingKey (key : String)
  | additionFailure (previous : Int)
  | unboundLocal (name : String)
  | zeroDivisor (op : AugmentedOp)
  | expressionArithmetic (error : RuntimeError) (diagnostic : String)
  | augmentedArithmetic (error : RuntimeError) (diagnostic : String)
  | repeatCountOutOfRange (count : Int)
  | sequenceSizeLimit (size : Nat)
  | listSubtraction
  | dictionaryUnionType
  | immutableTuple
  | guarded (frozen : Bool)
  | guardedValue (frozen : Bool)

public inductive StoreTarget where
  | list (values : List Int)
  | dict (entries : List (String × Int))
  | numericList (values : List (Int ⊕ UInt64))
  | numericDict (entries : List (String × (Int ⊕ UInt64)))
  | listValue (values : List (Int ⊕ String))
  | dictValue (key : String) (values : List (Int ⊕ String))
  | sequenceContents (rendered : String)

public structure StoreControl where
  name : String
  source : String
  expected : StoreResult
  target : StoreTarget
  events : List Int
  released : Bool := false

private def note :=
  "events=[0]\ndef note(mark,value):\n  events[0]=events[0],mark\n  return value\n"
private def listTarget := "[7,8]"
private def dictTarget := "{'b':7,'a':8}"
private def listContents : StoreTarget := .list [7,8]
private def dictContents : StoreTarget := .dict [("b",7),("a",8)]

private def setup (target : String) : String := note ++ "target=" ++ target ++ "\nalias=target\n"

private def comprehensionOperand (operand : String) : String :=
  "([" ++ operand ++ " for k in [0]])[0]"

private def comprehensionStore (receiver subscript rhs : String) : String :=
  comprehensionOperand receiver ++ "[" ++ comprehensionOperand subscript ++ "]=" ++ comprehensionOperand rhs

private def placedListStore :=
  setup listTarget ++ "def payload():\n  alias[0]=77\n  return note(1,9)\n" ++
    comprehensionStore "note(2,alias)" "note(3,1)" "payload()" ++ "\nout=alias[1]"

private def placedLocalStore :=
  setup listTarget ++ "def run():\n  " ++ comprehensionOperand "note(2,alias)" ++
    "[note(3,1)]=note(1,9)\n  return alias[1]\nout=run()"

private def placedGuardedStore :=
  setup listTarget ++ "def run():\n  for item in target:\n    " ++
    comprehensionStore "note(2,alias)" "note(3,0)" "note(1,9)" ++
    "\n    break\n  return alias[0]\nout=run()"

public def comprehensionStoreControls : List StoreControl := [
  ⟨"comprehension-indexed-store-order", placedListStore,
    .published 9, .list [77,9], [1,2,3], false⟩,
  ⟨"comprehension-indexed-store-placed-receiver", placedLocalStore,
    .published 9, .list [7,9], [1,2,3], false⟩,
  ⟨"comprehension-indexed-store-rhs-error", setup listTarget ++
    comprehensionStore "note(2,alias)" "note(3,1)" "len(note(1,9))" ++ "\nout=note(9,99)",
    .operandFailure, listContents, [1], false⟩,
  ⟨"comprehension-indexed-store-write-back-error", setup listTarget ++
    comprehensionStore "note(2,alias)" "note(3,7)" "note(1,9)" ++ "\nout=note(9,99)",
    .bounds 7 2, listContents, [1,2,3], false⟩,
  ⟨"comprehension-indexed-store-unhashable-key", setup dictTarget ++
    comprehensionStore "note(2,alias)" "note(3,[])" "note(1,9)" ++ "\nout=note(9,99)",
    .unhashableKey, dictContents, [1,2,3], false⟩,
  ⟨"comprehension-indexed-store-active-iterator", placedGuardedStore,
    .guarded false, listContents, [1,2,3], true⟩]

private def runStore (stmt : String) : String :=
  "def store():\n  " ++ stmt ++ "\n  return len(target)\nout=store()"
private def lastValue := "\n  for item in target:\n    last=item\n  return last\nout=store()"
private def operands := "note(2,alias)[note(3,1)] = note(1,9)"
private def badKey := "note(2,alias)[note(3,[])] = note(1,9)"

public def subscriptControls : List StoreControl := [
  ⟨"subscript-once-and-live-receiver", setup listTarget ++
    "def choose():\n  alias[0]=77\n  return note(3,1)\n" ++
    "def store():\n  note(2,alias)[choose()] = note(1,9)" ++ lastValue,
    .published 9, .list [77,9], [1,2,3], false⟩,
  ⟨"subscript-negative-and-chained", setup listTarget ++
    "def store():\n  if True:\n    ([alias][0][-1]) = 14" ++ lastValue,
    .published 14, .list [7,14], [], false⟩,
  ⟨"subscript-dict-replace-and-insert", setup dictTarget ++
    runStore "alias['b'] = note(1,9); alias[\"c\"] = note(2,10)",
    .published 3, .dict [("b",9),("a",8),("c",10)], [1,2], false⟩,
  ⟨"subscript-rhs-fails-first", setup listTarget ++
    runStore "note(2,alias)[note(3,1)] = len(note(1,9))", .operandFailure, listContents, [1], false⟩,
  ⟨"subscript-receiver-fails-second", setup listTarget ++
    runStore "len(note(2,9))[note(3,1)] = note(1,9)", .operandFailure, listContents, [1,2], false⟩,
  ⟨"subscript-index-fails-third", setup listTarget ++
    runStore "note(2,alias)[len(note(3,9))] = note(1,9)", .operandFailure, listContents, [1,2,3], false⟩,
  ⟨"subscript-invalid-receiver-after-operands", setup listTarget ++
    runStore "note(2,7)[note(3,1)] = note(1,9)", .invalidReceiver, listContents, [1,2,3], false⟩,
  ⟨"subscript-invalid-list-index", setup listTarget ++ runStore badKey, .indexType, listContents, [1,2,3], false⟩,
  ⟨"subscript-negative-bounds", setup listTarget ++
    runStore "note(2,alias)[-3] = note(1,9)", .bounds (-3) 2, listContents, [1,2], false⟩,
  ⟨"subscript-mutable-dict-key-check", setup dictTarget ++ runStore badKey,
    .unhashableKey, dictContents, [1,2,3], false⟩,
  ⟨"subscript-active-list", setup listTarget ++ runStore ("for item in target:\n    " ++ operands),
    .guarded false, listContents, [1,2,3], true⟩,
  ⟨"subscript-active-dict-before-hash", setup dictTarget ++ runStore ("for item in target:\n    " ++ badKey),
    .guarded false, dictContents, [1,2,3], true⟩]

public def frozenStoreLabel := "pkg:frozen-store"
public def frozenStoreSource := "items=" ++ listTarget ++ "\ntable=" ++ dictTarget ++ "\npayload=[7]\nboxed=[payload]"

private def loadedSetup (exported : String) : String :=
  "load('pkg:frozen-store', imported='" ++ exported ++ "')\n" ++ note ++ "target=imported\nalias=target\n"

private def loadedValueSetup : String :=
  "load('pkg:frozen-store', imported='boxed', saved='payload')\n" ++ note ++
    "target=imported\nalias=target\nvalue=saved\n"

public def frozenStoreControls : List StoreControl := [
  ⟨"subscript-frozen-list", loadedSetup "items" ++ runStore operands,
    .guarded true, listContents, [1,2,3], false⟩,
  ⟨"subscript-list-bounds-before-freeze", loadedSetup "items" ++
    runStore "note(2,alias)[note(3,9)] = note(1,9)", .bounds 9 2, listContents, [1,2,3], false⟩,
  ⟨"subscript-frozen-dict-before-hash", loadedSetup "table" ++ runStore badKey,
    .guarded true, dictContents, [1,2,3], false⟩]

private def boxedSetup (container : String) : String :=
  note ++ "value=[7]\ntarget=" ++ container ++ "\nalias=target\n"

private def indexedPlus := "note(1,alias)[note(2,0)] += note(3,[9])"

public def addIndexControls : List StoreControl := [
  ⟨"indexed-plus-integer-list", setup listTarget ++
    "def store():\n  note(1,alias)[note(2,1)] += note(3,9)" ++ lastValue,
    .published 17, .list [7,17], [1,2,3], false⟩,
  ⟨"indexed-plus-integer-dict", setup dictTarget ++ runStore "note(1,alias)['b'] += note(3,9)",
    .published 2, .dict [("b",16),("a",8)], [1,3], false⟩,
  ⟨"indexed-plus-saves-old-value-and-negative-index", setup "[7]" ++
    "holder=[target]\ndef grow():\n  alias[0]=101\n  holder[0]+=[77]\n  return note(3,9)\n" ++
    "def store():\n  note(1,alias)[-1] += grow()" ++ lastValue,
    .published 16, .list [101,16], [1,3], false⟩,
  ⟨"indexed-plus-self-extension", boxedSetup "[value]" ++
    "def store():\n  note(1,alias)[note(2,0)] += note(3,value)\n  return len(value)\nout=store()",
    .published 2, .listValue [.inl 7, .inl 7], [1,2,3], false⟩,
  ⟨"indexed-plus-tuple-and-range", boxedSetup "{'b':value}" ++
    "def store():\n  alias['b'] += (8,9)\n  alias['b'] += range(10,12)\n  return len(value)\nout=store()",
    .published 5, .dictValue "b" [.inl 7, .inl 8, .inl 9, .inl 10, .inl 11], [], false⟩,
  ⟨"indexed-plus-dictionary-keys", boxedSetup "[value]" ++
    "def store():\n  alias[0] += {'z':1,'aa':2}\n  return len(value)\nout=store()",
    .published 3, .listValue [.inl 7, .inr "z", .inr "aa"], [], false⟩,
  ⟨"indexed-plus-receiver-fails-first", setup listTarget ++
    runStore "len(note(1,9))[note(2,0)] += note(3,9)", .operandFailure, listContents, [1], false⟩,
  ⟨"indexed-plus-index-fails-second", setup listTarget ++
    runStore "note(1,alias)[len(note(2,9))] += note(3,9)", .operandFailure, listContents, [1,2], false⟩,
  ⟨"indexed-plus-rhs-fails-after-old-read", setup listTarget ++
    "def fail():\n  alias[0]=100\n  return len(note(3,9))\n" ++
    runStore "note(1,alias)[note(2,0)] += fail()", .operandFailure, .list [100,8], [1,2,3], false⟩,
  ⟨"indexed-plus-list-change-survives-active-store", boxedSetup "[value]" ++
    runStore ("for item in target:\n    " ++ indexedPlus),
    .guarded false, .listValue [.inl 7, .inl 9], [1,2,3], true⟩,
  ⟨"indexed-plus-dict-value-change-survives-active-store", boxedSetup "{'b':value}" ++
    runStore "for item in target:\n    note(1,alias)[note(2,item)] += note(3,[9])",
    .guarded false, .dictValue "b" [.inl 7, .inl 9], [1,2,3], true⟩,
  ⟨"indexed-plus-active-list-value-stops-before-store", boxedSetup "[value]" ++
    runStore ("for item in value:\n    " ++ indexedPlus),
    .guardedValue false, .listValue [.inl 7], [1,2,3], true⟩]

public def frozenAddIndexControls : List StoreControl := [
  ⟨"indexed-plus-frozen-integer-write", loadedSetup "items" ++
    runStore "note(1,alias)[note(2,0)] += note(3,9)", .guarded true, listContents, [1,2,3], false⟩,
  ⟨"indexed-plus-operation-before-frozen-write", loadedSetup "items" ++
    runStore "note(1,alias)[note(2,0)] += note(3,True)", .additionFailure 7, listContents, [1,2,3], false⟩,
  ⟨"indexed-plus-bounds-before-rhs", loadedSetup "items" ++
    runStore "note(1,alias)[note(2,9)] += note(3,9)", .bounds 9 2, listContents, [1,2], false⟩,
  ⟨"indexed-plus-missing-key-before-rhs", loadedSetup "table" ++
    runStore "note(1,alias)['absent'] += note(3,9)", .missingKey "absent", dictContents, [1], false⟩,
  ⟨"indexed-plus-frozen-list-value-stops-before-store",
    loadedValueSetup ++ runStore indexedPlus,
    .guardedValue true, .listValue [.inl 7], [1,2,3], false⟩]

public def indexedArithmeticControls : List StoreControl := [
  ⟨"indexed-subtraction-list", setup listTarget ++ runStore "note(1,alias)[note(2,0)] -= note(3,9)",
    .published 2, .list [-2,8], [1,2,3], false⟩,
  ⟨"indexed-multiplication-dict", setup dictTarget ++ runStore "note(1,alias)['a'] *= note(3,6)",
    .published 2, .dict [("b",7),("a",48)], [1,3], false⟩,
  ⟨"indexed-floor-division-negative-dividend", setup listTarget ++
    runStore "alias[0] = -7\n  note(1,alias)[note(2,0)] //= note(3,3)",
    .published 2, .list [-3,8], [1,2,3], false⟩,
  ⟨"indexed-modulo-negative-divisor", setup dictTarget ++ runStore "note(1,alias)['b'] %= -3",
    .published 2, .dict [("b",-2),("a",8)], [1], false⟩,
  ⟨"indexed-multiplication-saves-old-value-and-index", setup "[7]" ++
    "holder=[target]\ndef grow():\n  alias[0]=101\n  holder[0]+=[77]\n  return note(3,2)\n" ++
    "def store():\n  note(1,alias)[-1] *= grow()" ++ lastValue,
    .published 14, .list [101,14], [1,3], false⟩,
  ⟨"indexed-multiplication-active-write", setup listTarget ++
    runStore "for item in target:\n    note(1,alias)[note(2,0)] *= note(3,2)",
    .guarded false, listContents, [1,2,3], true⟩,
  ⟨"indexed-plus-extends-before-immutable-tuple-write", boxedSetup "[value]" ++
    runStore "note(1,(value,))[note(2,0)] += note(3,[9])",
    .immutableTuple, .listValue [.inl 7, .inl 9], [1,2,3], false⟩]

public def frozenIndexedArithmeticControls : List StoreControl := [
  ⟨"indexed-floor-zero-before-frozen-write", loadedSetup "items" ++
    runStore "note(1,alias)[note(2,0)] //= note(3,0)", .zeroDivisor .floorDiv, listContents, [1,2,3], false⟩,
  ⟨"indexed-modulo-zero-before-frozen-write", loadedSetup "table" ++
    runStore "note(1,alias)['b'] %= note(3,0)", .zeroDivisor .mod, dictContents, [1,3], false⟩,
  ⟨"indexed-missing-key-before-operation", loadedSetup "table" ++
    runStore "note(1,alias)['absent'] -= note(3,9)", .missingKey "absent", dictContents, [1], false⟩,
  ⟨"indexed-subtraction-does-not-extend-frozen-value", loadedValueSetup ++
    runStore "note(1,alias)[note(2,0)] -= note(3,9)", .listSubtraction, .listValue [.inl 7], [1,2,3], false⟩]

public def nameAugmentControls : List StoreControl := [
  ⟨"name-augment-integer-operators", setup "[0,0,0,0,0]" ++
    "def store(n):\n  n += note(1,3); target[0]=n\n  (n) -= note(2,14); target[1]=n\n" ++
    "  n *= note(3,3); target[2]=n\n  n //= note(4,5); target[3]=n\n" ++
    "  n %= note(5,2); target[4]=n\n  return n\nout=store(7)",
    .published 1, .list [10,-4,-12,-3,1], [1,2,3,4,5], false⟩,
  ⟨"name-augment-declares-unbound-local", setup listTarget ++ "n=27\n" ++
    runStore "n += note(1,9)",
    .unboundLocal "n", listContents, [], false⟩,
  ⟨"name-augment-in-unreached-branch-shadows-global", setup listTarget ++ "n=27\n" ++
    runStore "note(1,n)\n  if False:\n    n *= note(2,9)",
    .unboundLocal "n", listContents, [], false⟩,
  ⟨"name-augment-rhs-error-retains-effects", setup listTarget ++
    "def fail():\n  alias[0]=100\n  return len(note(1,9))\n" ++
    runStore "n=7; n *= fail(); alias[1]=99",
    .operandFailure, .list [100,8], [1], false⟩,
  ⟨"name-augment-zero-divisor-retains-rhs-effects", setup listTarget ++
    "def divisor():\n  alias[0]=100\n  return note(1,0)\n" ++
    runStore "n=7; n //= divisor(); alias[1]=99",
    .zeroDivisor .floorDiv, .list [100,8], [1], false⟩,
  ⟨"name-augment-self-extension", setup listTarget ++
    "def store(xs):\n  if True:\n    xs += note(1,alias)\n  return len(xs)\nout=store(target)",
    .published 4, .list [7,8,7,8], [1], false⟩,
  ⟨"name-augment-saved-list-sees-rhs-mutation", setup listTarget ++
    "def rhs():\n  alias[0]=100\n  return note(1,(9,))\n" ++
    "def store():\n  xs=target; xs += rhs()\n  return len(xs)\nout=store()",
    .published 3, .list [100,8,9], [1], false⟩,
  ⟨"name-augment-active-list-blocks-in-place-write", boxedSetup "[value]" ++
    runStore "xs=value\n  for item in value:\n    xs += note(1,[9])\n  alias[0]=[99]",
    .guardedValue false, .listValue [.inl 7], [1], true⟩,
  ⟨"name-augment-active-list-does-not-block-lexical-write", setup listTarget ++
    "def store():\n  n=0\n  for item in target:\n    n += note(item,item)\n  return n\nout=store()",
    .published 15, listContents, [7,8], false⟩]

public def frozenNameAugmentControls : List StoreControl := [
  ⟨"name-augment-frozen-list-blocks-in-place-write", loadedValueSetup ++
    runStore "xs=value; xs += note(1,[9]); note(2,0)",
    .guardedValue true, .listValue [.inl 7], [1], false⟩]

public def moduleIndexedControls : List StoreControl := [
  ⟨"module-indexed-rhs-before-target", setup listTarget ++
    "(note(2,alias)[note(3,1)]) = note(1,9)\nout=len(alias)",
    .published 2, .list [7,9], [1,2,3], false⟩,
  ⟨"module-indexed-dict-write-and-augmentation", setup dictTarget ++
    "alias['c']=note(1,9); note(2,alias)['b'] *= note(3,4)\n" ++
    "alias['a'] %= note(4,3)\nout=len(target)",
    .published 3, .dict [("b",28),("a",2),("c",9)], [1,2,3,4], false⟩,
  ⟨"module-indexed-rhs-error-preempts-target", setup listTarget ++
    "def fail():\n  alias[0]=100\n  return len(note(1,9))\n" ++
    "note(2,alias)[note(3,0)] = fail()\nalias[1]=99\nout=len(alias)",
    .operandFailure, .list [100,8], [1], true⟩,
  ⟨"module-indexed-augmented-read-error-preempts-rhs", setup dictTarget ++
    "note(1,alias)['absent'] -= note(3,9)\nalias['b']=99\nout=len(alias)",
    .missingKey "absent", dictContents, [1], true⟩,
  ⟨"module-indexed-inner-extension-survives-write-error", boxedSetup "[value]" ++
    "note(1,(value,))[note(2,0)] += note(3,[9])\nalias[0]=[99]\nout=len(value)",
    .immutableTuple, .listValue [.inl 7, .inl 9], [1,2,3], true⟩]

public def loadedModuleIndexedControls : List StoreControl := [
  ⟨"module-indexed-publishes-mutated-copy", "load('pkg:frozen-store', imported='items')\n" ++
    setup "list(imported)" ++
    "note(2,alias)[note(3,1)] = note(1,9)\n" ++
    "note(4,alias)[note(5,0)] //= note(6,2)\nout=len(alias)",
    .published 2, .list [3,9], [1,2,3,4,5,6], false⟩,
  ⟨"module-indexed-frozen-import-write", loadedSetup "items" ++
    "note(2,alias)[note(3,0)] = note(1,9)\nnote(4,0)\nout=len(alias)",
    .guarded true, listContents, [1,2,3], false⟩,
  ⟨"module-indexed-frozen-import-augmented-write", loadedSetup "table" ++
    "note(1,alias)['b'] += note(3,9)\nnote(4,0)\nout=len(alias)",
    .guarded true, dictContents, [1,3], false⟩,
  ⟨"module-indexed-operation-error-preempts-frozen-write", loadedSetup "items" ++
    "note(1,alias)[0] //= note(3,0)\nnote(4,0)\nout=len(alias)",
    .zeroDivisor .floorDiv, listContents, [1,3], false⟩]

public def numericAugmentControls : List StoreControl := [
  ⟨"name-augment-binary64-matrix-and-shadowing", setup "[0,0,0,0,0,0]" ++
    "seed=99\ndef store(seed):\n  seed += note(1,.5); alias[0]=seed\n" ++
    "  (seed) -= note(2,1); alias[1]=seed\n  seed *= note(3,-0.0); alias[2]=seed\n" ++
    "  seed /= note(4,2); alias[3]=seed\n  seed //= note(5,2.0); alias[4]=seed\n" ++
    "  seed %= note(6,3); alias[5]=seed\n  return seed\n" ++
    "result=store(3)\nout=result if seed==99 else 99",
    .publishedFloat 0x8000000000000000,
    .numericList [.inr 0x400c000000000000, .inr 0x4004000000000000, .inr 0x8000000000000000,
      .inr 0x8000000000000000, .inr 0x8000000000000000, .inr 0x8000000000000000],
    [1,2,3,4,5,6], false⟩,
  ⟨"name-augment-signed-bitwise-and-shift-matrix", setup "[0,0,0,0,0]" ++
    "def store(n):\n  n &= note(1,14); alias[0]=n\n  n ^= note(2,-2); alias[1]=n\n" ++
    "  n |= note(3,2); alias[2]=n\n  n <<= note(4,2); alias[3]=n\n" ++
    "  n >>= note(5,3); alias[4]=n\n  return n\nout=store(-9)",
    .published (-3), .list [6,-8,-6,-24,-3], [1,2,3,4,5], false⟩,
  ⟨"name-augmented-division-reads-shadowing-slot-before-rhs", setup listTarget ++
    "n=42\n" ++ runStore "(n) /= note(1,2)",
    .unboundLocal "n", listContents, [], false⟩,
  ⟨"name-augmented-division-conversion-before-type-error", setup listTarget ++
    "def rhs():\n  alias[0]=100\n  return note(1,True)\n" ++
    "def store(n):\n  n /= rhs()\n  alias[1]=99\n  return n\nout=store((1<<400)<<400<<300)",
    .augmentedArithmetic (.floatConversionOverflow (1 <<< 1100)) "int too large to convert to float",
    .list [100,8], [1], true⟩,
  ⟨"name-augmented-add-conversion-failure-preempts-write", setup listTarget ++
    "def rhs():\n  alias[0]=100\n  return note(1,.5)\n" ++
    "def store(n):\n  n += rhs()\n  alias[1]=99\n  return n\nout=store((1<<400)<<400<<300)",
    .augmentedArithmetic (.floatConversionOverflow (1 <<< 1100)) "int too large to convert to float",
    .list [100,8], [1], true⟩,
  ⟨"indexed-augmented-division-saves-old-value-and-raw-index", setup "[-0.0]" ++
    "holder=[alias]\ndef grow():\n  alias[0]=100\n  holder[0]+=[77]\n  return note(3,2)\n" ++
    "def store():\n  note(1,alias)[note(2,-1)] /= grow()\n  return alias[-1]\nout=store()",
    .publishedFloat 0x8000000000000000, .numericList [.inl 100, .inr 0x8000000000000000], [1,2,3], false⟩,
  ⟨"indexed-augmented-zero-preserves-rhs-mutation-and-skips-store", setup listTarget ++
    "def divisor():\n  alias[0]=100\n  return note(3,-0.0)\n" ++
    runStore "note(1,alias)[note(2,0)] /= divisor()\n  alias[1]=99",
    .augmentedArithmetic (.zeroDivisor .div) "floating-point division by zero", .list [100,8], [1,2,3], true⟩,
  ⟨"indexed-augmented-rhs-error-preempts-division-conversion", setup listTarget ++
    "alias[0]=(1<<400)<<400<<300\n" ++
    "def rhs():\n  alias[0]=100\n  return len(note(3,9))\n" ++
    runStore "note(1,alias)[note(2,0)] /= rhs()\n  alias[1]=99",
    .operandFailure, .list [100,8], [1,2,3], true⟩,
  ⟨"indexed-augmented-division-active-write-releases-iterator", setup listTarget ++
    runStore "for item in target:\n    note(1,alias)[note(2,0)] /= note(3,2)",
    .guarded false, listContents, [1,2,3], true⟩,
  ⟨"indexed-augmented-left-shift-dict", setup dictTarget ++
    runStore "note(1,alias)[note(2,'b')] <<= note(3,5)",
    .published 2, .dict [("b",224),("a",8)], [1,2,3], false⟩,
  ⟨"indexed-augmented-left-shift-resource-limit", setup dictTarget ++
    runStore "note(1,alias)[note(2,'b')] <<= note(3,512)",
    .augmentedArithmetic (.leftShiftTooLarge 512) "shift count too large", dictContents, [1,2,3], true⟩,
  ⟨"module-indexed-augmented-numeric-dict", setup dictTarget ++
    "alias['b'] -= note(1,.25)\nnote(2,alias)['a'] /= note(3,4)\nalias['a'] %= note(4,-1.5)\nout=alias['a']",
    .publishedFloat 0xbff0000000000000,
    .numericDict [("b",.inr 0x401b000000000000),("a",.inr 0xbff0000000000000)], [1,2,3,4], false⟩,
  ⟨"module-indexed-augmented-bitwise-or-and-shift", setup listTarget ++
    "note(1,alias)[0] |= note(2,8)\nalias[0] >>= note(3,2)\nout=alias[0]",
    .published 3, .list [3,8], [1,2,3], false⟩,
  ⟨"module-indexed-augmented-negative-count-retains-effects", setup listTarget ++
    "def count():\n  alias[0]=100\n  return note(2,-1)\n" ++
    "note(1,alias)[0] >>= count()\nalias[1]=99\nout=len(alias)",
    .augmentedArithmetic (.negativeShiftCount (-1)) "negative shift count", .list [100,8], [1,2], true⟩]

public def loadedNumericAugmentControls : List StoreControl := [
  ⟨"module-indexed-augmented-division-freezes-mutable-copy",
    "load('pkg:frozen-store', imported='items')\n" ++ setup "list(imported)" ++
    "note(1,alias)[0] /= note(2,2)\nout=alias[0]",
    .publishedFloat 0x400c000000000000, .numericList [.inr 0x400c000000000000,.inl 8], [1,2], false⟩,
  ⟨"module-indexed-augmented-binary64-result-before-frozen-write", loadedSetup "items" ++
    "note(1,alias)[0] /= note(2,2)\nnote(3,0)\nout=len(alias)",
    .guarded true, listContents, [1,2], false⟩,
  ⟨"module-indexed-augmented-float-zero-before-frozen-write", loadedSetup "table" ++
    "note(1,alias)['b'] /= note(2,-0.0)\nnote(3,0)\nout=len(alias)",
    .augmentedArithmetic (.zeroDivisor .div) "floating-point division by zero", dictContents, [1,2], false⟩]

private def moduleNameDivision := "n=1\nn/=2"
public def numericAugmentProfileControls : List (String × String × String × String) := [
  ("numeric-augment-go-rejects-module-name-rebinding", moduleNameDivision,
    "validation", "cannot reassign global n")]

public def dictionaryUnionControls : List StoreControl := [
  ⟨"dictionary-union-ordered-overlap-and-fresh-slots", setup dictTarget ++
    "right={'a':2,'c':9,'d':13}\njoined=note(1,alias)|note(2,right)\njoined['b']=20\n" ++
    "out=joined['a'] if list(joined)==['b','a','c','d'] and right['a']==2 else 0",
    .published 2, dictContents, [1,2], false⟩,
  ⟨"dictionary-union-shares-child-values-with-fresh-outer-table", boxedSetup "{'a':value}" ++
    "def f():\n  joined=note(1,alias)|note(2,{'a':[99],'b':value})\n" ++
    "  joined['b'][0]=10\n  joined['b']=[11]\n  return joined['a'][0]+alias['a'][0]\nout=f()",
    .published 109, .dictValue "a" [.inl 10], [1,2], false⟩,
  ⟨"dictionary-union-uses-live-left-after-rhs-mutation", setup dictTarget ++
    "def rhs():\n  alias['b']=12\n  alias['late']=4\n  return note(2,{'a':99,'new':5})\n" ++
    "joined=note(1,alias)|rhs()\nout=joined['b']+joined['a']+joined['new']",
    .published 116, .dict [("b",12),("a",8),("late",4)], [1,2], false⟩,
  ⟨"dictionary-union-retains-original-tuple-and-float-key", setup listTarget ++
    "left={}\nleft[(-0.0,'k')]=7\nleft['end']=8\nright={}\nright[(0,'k')]=9\n" ++
    "right['next']=2\njoined=left|right\nks=list(joined)\n" ++
    "out=ks[0][0] if len(ks)==3 and joined[(0,'k')]==9 and ks[1]=='end' and ks[2]=='next' else 99",
    .publishedFloat 0x8000000000000000, listContents, [], false⟩,
  ⟨"dictionary-union-distinguishes-unequal-colliding-keys", setup listTarget ++
    "left={}\nleft[0]=7\nright={}\nright[4294967296]=9\njoined=left|right\n" ++
    "out=joined[0]+joined[4294967296] if list(joined)==[0,4294967296] else 0",
    .published 16, listContents, [], false⟩,
  ⟨"dictionary-union-reads-an-active-dictionary", setup dictTarget ++
    "def f():\n  for key in alias:\n    joined=alias|note(1,{'c':9})\n    return len(joined)\nout=f()",
    .published 3, dictContents, [1], false⟩,
  ⟨"dictionary-union-rhs-error-preserves-mutation", setup dictTarget ++
    "def rhs():\n  alias['a']=99\n  return len(note(2,9))\n" ++
    "out=note(1,alias)|rhs()\nalias['b']=100",
    .operandFailure, .dict [("b",7),("a",99)], [1,2], true⟩,
  ⟨"dictionary-union-mixed-carriers-fail-after-both-operands", setup dictTarget ++
    "out=note(1,alias)|note(2,3)\nalias['a']=99",
    .expressionArithmetic (.binaryType .bitOr) "unknown binary op: dict | int", dictContents, [1,2], true⟩,
  ⟨"dictionary-in-place-union-keeps-lexical-alias-and-self-union", setup dictTarget ++
    "def f(d):\n  (d)|=note(1,{'a':20,'c':9})\n  d|=note(2,d)\n  d['b']=100\n  return len(d)\nout=f(alias)",
    .published 3, .dict [("b",100),("a",20),("c",9)], [1,2], false⟩,
  ⟨"module-indexed-dictionary-in-place-union-keeps-old-inner-reference", setup dictTarget ++
    "outer={'d':alias}\ndef rhs():\n  outer['d']={}\n  return note(3,{'a':99,'c':10})\n" ++
    "note(1,outer)[note(2,'d')]|=rhs()\nout=outer['d']['c']",
    .published 10, .dict [("b",7),("a",99),("c",10)], [1,2,3], false⟩,
  ⟨"dictionary-in-place-union-retains-change-before-immutable-outer-store", setup dictTarget ++
    runStore "note(1,(alias,))[note(2,0)]|=note(3,{'a':11,'c':10})",
    .immutableTuple, .dict [("b",7),("a",11),("c",10)], [1,2,3], true⟩,
  ⟨"dictionary-in-place-union-active-guard-even-for-empty-right", setup dictTarget ++
    runStore "d=alias\n  for key in alias:\n    d|=note(1,{})",
    .guarded false, dictContents, [1], true⟩]

public def loadedDictionaryUnionControls : List StoreControl := [
  ⟨"dictionary-union-of-frozen-operands-produces-editable-result",
    "load('pkg:frozen-store', imported='table')\n" ++ setup "imported|imported" ++
    "alias['b']=note(1,100)\nout=len(alias)",
    .published 2, .dict [("b",100),("a",8)], [1], false⟩,
  ⟨"dictionary-in-place-union-admits-frozen-right",
    "load('pkg:frozen-store', imported='table')\n" ++ setup "{'b':100,'c':9}" ++
    "outer=[alias]\nouter[0]|=note(1,imported)\nout=len(alias)",
    .published 3, .dict [("b",7),("c",9),("a",8)], [1], false⟩,
  ⟨"dictionary-in-place-union-frozen-guard-even-for-empty-right", loadedSetup "table" ++
    runStore "d=alias; d|=note(1,{}); note(2,0)",
    .guarded true, dictContents, [1], false⟩,
  ⟨"dictionary-in-place-union-type-error-precedes-frozen-guard", loadedSetup "table" ++
    runStore "d=alias; d|=note(1,3); note(2,0)",
    .dictionaryUnionType, dictContents, [1], false⟩]

private def deepUnionInputs :=
  "def deep(x):\n  for i in range(10):\n    x=(x,)\n  return x\n" ++
  "key=deep(0)\nleft={'x':1}\nleft[key]=5\nright={'before':2}\nright[key]=9\nright['after']=3\n"

private def deepOrdinaryUnion := deepUnionInputs ++
  "joined=left|right\nout=len(joined)*100+(joined['after'] if 'after' in joined else 0)"

private def deepInPlaceUnion := deepUnionInputs ++
  "def f(d):\n  d|=right\n  return len(d)*100+(d['after'] if 'after' in d else 0)\nout=f(left)"

public def dictionaryUnionProfileControls : List (String × String × String × String) := [
  ("dictionary-go-union-suppresses-deep-key-error-and-retains-prefix", deepOrdinaryUnion, "publication", "300"),
  ("dictionary-go-in-place-union-suppresses-deep-key-error-and-retains-prefix", deepInPlaceUnion, "publication", "300")]


public def subscriptReadControls : List StoreControl := [
  ⟨"subscript-read-function-contexts", setup listTarget ++ "def id(x):\n  return x\n" ++
    "def pick(xs):\n  saved=[note(1,xs)[0], (note(2,xs)[-1],)]\n  if saved[0]:\n" ++
    "    return id(x=saved[-1][0])\n  return 0\nout=pick(alias)",
    .published 8, listContents, [1,2], false⟩,
  ⟨"subscript-read-alternates-with-calls", setup listTarget ++
    "def carry(x):\n  return (x,)\ndef functions():\n  return [carry]\n" ++
    "out=(functions()[note(1,0)])(note(2,alias)[0])[note(3,0)]",
    .published 7, listContents, [1,2,3], false⟩,
  ⟨"subscript-read-dict-values-and-byte-string", setup listTarget ++
    "out={'a': 0, 'b': note(1,alias)[-1]}['ab'[-1]]",
    .published 8, listContents, [1], false⟩,
  ⟨"subscript-read-range-negative", setup listTarget ++ "out=range(2,9,2)[-2]",
    .published 6, listContents, [], false⟩,
  ⟨"subscript-read-after-index-side-effect", setup listTarget ++
    "def key():\n  alias[0]=77\n  return note(2,0)\nout=note(1,alias)[key()]",
    .published 77, .list [77,8], [1,2], false⟩,
  ⟨"subscript-read-receiver-error-skips-index", setup listTarget ++
    "out=len(note(1,9))[note(2,0)]\nalias[0]=99",
    .operandFailure, listContents, [1], true⟩,
  ⟨"subscript-read-index-error-skips-later-index", setup listTarget ++
    "out=note(1,alias)[len(note(2,9))][note(3,0)]\nalias[0]=99",
    .operandFailure, listContents, [1,2], true⟩,
  ⟨"subscript-read-missing-key-skips-call-operands", setup dictTarget ++
    "def key():\n  alias['a']=100\n  return note(2,'absent')\n" ++
    "out=note(1,alias)[key()](note(3,0))\nalias['b']=99",
    .missingKey "absent", .dict [("b",7),("a",100)], [1,2], true⟩,
  ⟨"subscript-read-out-of-range-skips-display-tail", setup listTarget ++
    "out=[note(1,9), note(2,alias)[note(3,8)], note(4,99)]\nalias[0]=99",
    .bounds 8 2, listContents, [1,2,3], true⟩,
  ⟨"subscript-read-unhashable-key", setup dictTarget ++
    "out=note(1,alias)[note(2,[])]\nalias['b']=99",
    .unhashableKey, dictContents, [1,2], true⟩]

private def wideSubscript := "out=range(-2147483648,2147483647)[2147483648]"
private def incompleteUTF8Subscript := "out=len('é'[0])"

/-- The Go side of two intentional differences, on the exact sources checked below. -/
public def subscriptReadProfileControls : List (String × String × String × String) := [
  ("subscript-read-exact-range-offset", wideSubscript, "runtime", "range index: 2147483648 out of range"),
  ("subscript-read-incomplete-utf8-byte", incompleteUTF8Subscript, "publication", "1")]

private def sliceFreshness : StoreControl :=
  ⟨"slice-read-fresh-outer-shared-elements", boxedSetup "[value]" ++
    "copy=alias[:]; empty=alias[:0]; empty2=empty[:]\nwhole=(value,); part=whole[::]\n" ++
    "copy[0][0]=9; seen=target[0][0]\ncopy[0]=[11]; part[0][0]=10\nout=seen",
    .published 9, .listValue [.inl 10], [], false⟩

public def sliceReadControls : List StoreControl := [
  ⟨"slice-read-reached-heap-and-operand-order", setup listTarget ++
    "def end():\n  alias[0]=77\n  return note(3,2)\n" ++
    "out=note(1,alias)[note(2,0):end():note(4,1)][0]",
    .published 77, .list [77,8], [1,2,3,4], false⟩,
  ⟨"slice-read-function-contexts", setup "[7,8,9,10]" ++
    "def pick(xs):\n  saved=xs[-4:-1:2]\n  if saved[::-1]:\n    return saved[::-1][0]\n" ++
    "  return 0\nout=pick(alias)",
    .published 9, .list [7,8,9,10], [], false⟩,
  ⟨"slice-read-chain-with-calls-and-indices", setup listTarget ++
    "def carry(x):\n  return x\ndef functions():\n  return (carry,)\n" ++
    "out=(functions()[::][0])(note(1,alias)[::-1])[note(2,0)]",
    .published 8, listContents, [1,2], false⟩,
  ⟨"slice-read-none-and-explicit-reverse-stop", setup listTarget ++
    "out=len(alias[None:None:None][:-1:-1])",
    .published 0, listContents, [], false⟩,
  ⟨"slice-read-string-byte-endpoints", setup listTarget ++ "out=len('aé🙂z'[1:-1])",
    .published 6, listContents, [], false⟩,
  ⟨"slice-read-string-stride", setup listTarget ++ "out={'za':7}['aéz'[::-3]]",
    .published 7, listContents, [], false⟩,
  ⟨"slice-read-lazy-range", setup listTarget ++ "out=range(2,20,3)[1:-1:2][::-1][-1]",
    .published 5, listContents, [], false⟩,
  sliceFreshness,
  ⟨"slice-read-receiver-error-skips-bounds", setup listTarget ++
    "out=len(note(1,9))[note(2,0):note(3,1):note(4,0)]\nalias[0]=99",
    .operandFailure, listContents, [1], true⟩,
  ⟨"slice-read-start-error-skips-later-bounds", setup listTarget ++
    "out=note(1,alias)[len(note(2,9)):note(3,1):note(4,0)]\nalias[0]=99",
    .operandFailure, listContents, [1,2], true⟩,
  ⟨"slice-read-stop-failure-preempts-bound-validation", setup listTarget ++
    "def end():\n  alias[0]=99\n  return len(note(3,9))\n" ++
    "out=note(1,alias)[note(2,True):end():note(4,0)][note(5,0)]\nalias[1]=99",
    .operandFailure, .list [99,8], [1,2,3], true⟩,
  ⟨"slice-read-target-check-follows-all-operands", setup dictTarget ++
    "out=note(1,alias)[note(2,True):note(3,True):note(4,0)]\nnote(5,0)",
    .sliceTarget, dictContents, [1,2,3,4], true⟩,
  ⟨"slice-read-zero-stride-preempts-bound-types", setup listTarget ++
    "out=note(1,alias)[note(2,True):note(3,True):note(4,0)]\nnote(5,0)",
    .zeroSliceStride, listContents, [1,2,3,4], true⟩,
  ⟨"slice-read-stride-type-before-start-type", setup listTarget ++
    "out=note(1,alias)[note(2,True):note(3,True):note(4,True)]",
    .sliceStrideType, listContents, [1,2,3,4], true⟩,
  ⟨"slice-read-start-type-before-stop-type", setup listTarget ++
    "out=note(1,alias)[note(2,True):note(3,True):note(4,None)]",
    .sliceStartType, listContents, [1,2,3,4], true⟩,
  ⟨"slice-read-stop-type-with-reverse-stride", setup listTarget ++
    "out=note(1,alias)[:note(2,True):note(3,-1)]",
    .sliceStopType, listContents, [1,2,3], true⟩]

private def wideSliceStart := "out=len([1,2,3][2147483648:])"
private def wideSliceStride := "out=len(range(9)[::2147483648])"
private def incompleteUTF8Slice := "out=len('é'[:1])"

/-- The Go side of profile differences on sources checked in Lean below. -/
public def sliceReadProfileControls : List (String × String × String × String) := [
  ("slice-read-exact-start", wideSliceStart, "runtime", "invalid start index: 2147483648 out of range"),
  ("slice-read-exact-stride", wideSliceStride, "runtime", "invalid slice step: 2147483648 out of range"),
  ("slice-read-incomplete-utf8", incompleteUTF8Slice, "publication", "1")]

public def comparisonControls : List StoreControl := [
  ⟨"comparison-ordered-scalars-and-strings", setup listTarget ++
    "out=7 if False < True and -2 <= -2 and 9 > 3 and 'é' >= 'é' and 'é' < '雪' and not (3 > 3) else 0",
    .published 7, listContents, [], false⟩,
  ⟨"comparison-equality-recursive-values", setup listTarget ++
    "out=7 if [1,(2,)] == [1,(2,)] and {'a':[1], 'b':(2,)} == {'b':(2,), 'a':[1]} " ++
    "and [1] != (1,) and False != 0 and None == None and (1 < 2) == True else 0",
    .published 7, listContents, [], false⟩,
  ⟨"comparison-membership-hits-and-misses", setup listTarget ++
    "out=7 if [1] in [[1]] and (1,) in ((1,),) and False not in [0] " ++
    "and 'a' in {'a':0} and 'missing' not in {'a':0} and not (8 in ()) else 0",
    .published 7, listContents, [], false⟩,
  ⟨"comparison-precedence-with-reached-effects", setup listTarget ++
    "def pick():\n" ++
    "  return note(5,7) if not note(1,3) in note(2,[1,2]) and note(3,0) or note(4,9) else note(99,0)\n" ++
    "out=pick()",
    .published 7, listContents, [1,2,3,4,5], false⟩,
  ⟨"comparison-negate-ignores-boolean-name-shadowing", setup listTarget ++
    "True=0; False=1\nout=7 if not [] and not (not [1]) else 0",
    .published 7, listContents, [], false⟩,
  ⟨"comparison-reads-reached-heap-after-rhs", setup listTarget ++
    "def rhs():\n  alias[0]=77\n  return note(2,[77,8])\n" ++
    "out=7 if note(1,alias) == rhs() else 0",
    .published 7, .list [77,8], [1,2], false⟩,
  ⟨"comparison-in-display-and-named-operand", setup listTarget ++
    "def pick(flag):\n  if flag:\n    return 7\n  return 0\n" ++
    "out=pick(flag=[7 in alias, False][0] and alias[-1] >= alias[0])",
    .published 7, listContents, [], false⟩,
  ⟨"comparison-with-short-circuit-skips-errors", setup listTarget ++
    "out=7 if False and 1 in note(9,0) or 1 not in [] or 1 < note(8,True) else 0",
    .published 7, listContents, [], false⟩,
  ⟨"comparison-left-error-skips-right-and-conditional", setup listTarget ++
    "out=note(3,7) if len(note(1,9)) in note(2,[9]) else note(4,0)\nalias[0]=99",
    .operandFailure, listContents, [1], true⟩,
  ⟨"comparison-right-error-keeps-effects", setup listTarget ++
    "def fail():\n  alias[0]=77\n  return len(note(2,9))\n" ++
    "out=note(3,7) if note(1,9) not in fail() else note(4,0)\nalias[1]=99",
    .operandFailure, .list [77,8], [1,2], true⟩,
  ⟨"comparison-mixed-order-error-after-rhs", setup listTarget ++
    "out=7 if note(1,1) < note(2,True) else 0\nalias[0]=99",
    .mixedOrder, listContents, [1,2], true⟩,
  ⟨"comparison-membership-target-error-after-rhs", setup listTarget ++
    "out=7 if note(1,1) in note(2,2) else 0\nalias[0]=99",
    .scalarMembershipTarget, listContents, [1,2], true⟩]

private def unhashableMembership := "out=7 if [] not in {} else 0"
private def wideRangeMembership := "out=7 if 2147483648 in range(2147483647,2147483649) else 0"
private def byteFragmentMembership := "out=7 if 'é'[1:] in 'é' else 0"

public def arithmeticExpressionControls : List StoreControl := [
  ⟨"arithmetic-additive-and-multiplicative-associativity", setup listTarget ++
    "out=7 if 20-6-3 == 11 and 42//5%3 == 2 and 42//(5%3) == 21 and 20//3*2 == 12 " ++
    "and 2+3*4-5 == 9 and not 2+3*-4 < -10 and -2 * -3 + -+4 == 2 else 0",
    .published 7, listContents, [], false⟩,
  ⟨"arithmetic-postfix-signs-and-named-operand", setup listTarget ++
    "def pick(x):\n  n = -note(1,[x])[0] + +note(2,x) * (note(3,7) - x)\n  return n + note(4,x)\n" ++
    "out=pick(x=1+2)", .published 12, listContents, [1,2,3,4], false⟩,
  ⟨"arithmetic-signed-floor-and-modulo", setup listTarget ++
    "out=7 if -7//3 == -3 and -7%3 == 2 and 7//-3 == -3 and 7%-3 == -2 " ++
    "and -7//-3 == 2 and -7%-3 == -1 else 0",
    .published 7, listContents, [], false⟩,
  ⟨"arithmetic-exact-beyond-machine-width", setup listTarget ++
    "huge=18446744073709551616\n" ++
    "out=7 if huge*huge == 340282366920938463463374607431768211456 " ++
    "and -(huge+1)//3 == -6148914691236517206 and (huge+1)%-3 == -1 else 0",
    .published 7, listContents, [], false⟩,
  ⟨"arithmetic-reached-divisor-error-skips-next-operation", setup listTarget ++
    "def rhs():\n  alias[0]=77\n  return note(2,0)\n" ++
    "out=note(1,9)//rhs() + note(3,11)\nalias[1]=99",
    .expressionArithmetic (.zeroDivisor .floorDiv) "floored division by zero", .list [77,8], [1,2], true⟩,
  ⟨"arithmetic-reached-modulo-zero", setup listTarget ++
    "out=note(1,9) % note(2,0)\nalias[0]=99",
    .expressionArithmetic (.zeroDivisor .mod) "integer modulo by zero", listContents, [1,2], true⟩,
  ⟨"arithmetic-wrong-type-with-zero-divisor", setup listTarget ++
    "out=note(1,True) // note(2,0)\nalias[0]=99",
    .expressionArithmetic (.binaryType .floorDiv) "unknown binary op: bool // int", listContents, [1,2], true⟩,
  ⟨"arithmetic-sign-type-failure-after-operand", setup listTarget ++
    "out=-note(1,alias)\nalias[0]=99",
    .expressionArithmetic (.unaryType .negative) "unknown unary op: - list", listContents, [1], true⟩,
  ⟨"arithmetic-failed-left-operand-skips-right", setup listTarget ++
    "out=(len(note(1,9)) + note(2,5)) * note(3,0)\nalias[0]=99",
    .operandFailure, listContents, [1], true⟩,
  ⟨"arithmetic-right-operand-error-precedes-type-check", setup listTarget ++
    "out=note(1,True) + len(note(2,9))\nalias[0]=99",
    .operandFailure, listContents, [1,2], true⟩]

public def sequenceArithmeticControls : List StoreControl := [
  ⟨"sequence-strings-use-utf8-bytes-and-both-multiplier-positions", setup listTarget ++
    "def f():\n  left=note(1,'猫') + note(2,'é')\n  right=note(3,2)*note(4,'λ')\n" ++
    "  return len(left + right*2) if left=='猫é' and right=='λλ' else 0\nout=f()",
    .published 13, listContents, [1,2,3,4], false⟩,
  ⟨"sequence-list-concatenation-copies-slots-and-keeps-child-aliases", boxedSetup "[value]" ++
    "def f():\n  joined=note(1,alias) + note(2,[value])\n" ++
    "  joined[0][0]=9\n  joined[1]=[77]\n  return len(joined)\nout=f()",
    .published 2, .listValue [.inl 9], [1,2], false⟩,
  ⟨"sequence-list-repetition-copies-slots-and-keeps-child-aliases", boxedSetup "[value]" ++
    "def f():\n  copies=note(1,2)*note(2,alias)\n  copies[1][0]=11\n" ++
    "  copies[0]=[99]\n  return len(copies)\nout=f()",
    .published 2, .listValue [.inl 11], [1,2], false⟩,
  ⟨"sequence-empty-suffix-and-unit-count-still-create-fresh-lists", setup listTarget ++
    "a=alias+[]\nb=alias*1\na[0]=10\nb[1]=11\nout=a[0]+b[1]+alias[0]+alias[1]",
    .published 36, listContents, [], false⟩,
  ⟨"sequence-tuple-operations-keep-shared-mutable-fields", boxedSetup "[value]" ++
    "def f():\n  pair=note(1,(value,))+note(2,(value,))\n  copies=pair*2\n" ++
    "  copies[3][0]=10\n  return len(copies)\nout=f()",
    .published 4, .listValue [.inl 10], [1,2], false⟩,
  ⟨"sequence-tuple-results-have-their-canonical-keys", setup listTarget ++
    "keys={}\nkeys[(1,2)+(3,)]=7\nkeys[2*(4,)]=11\nout=keys[(1,2,3)]+keys[(4,4)]",
    .published 18, listContents, [], false⟩,
  ⟨"sequence-reads-live-left-after-rhs-mutation", setup listTarget ++
    "def rhs():\n  alias[0]=99\n  return note(2,[10])\n" ++
    "result=note(1,alias)+rhs()\nout=result[0]+result[2]",
    .published 109, .list [99,8], [1,2], false⟩,
  ⟨"sequence-rhs-error-preempts-combination", setup listTarget ++
    "def rhs():\n  alias[0]=99\n  return len(note(2,9))\n" ++
    "out=note(1,alias)+rhs()\nalias[1]=99",
    .operandFailure, .list [99,8], [1,2], true⟩,
  ⟨"sequence-nonpositive-and-empty-counts", setup listTarget ++
    "huge=1<<100\nout=7 if ''*huge=='' and huge*[]==[] and ()*(-huge)==() " ++
    "and alias*(-2147483648)==[] and (1,)*0==() and 'é'*(-1)=='' else 0",
    .published 7, listContents, [], false⟩,
  ⟨"sequence-boolean-rejected-even-for-empty-list", setup listTarget ++
    "out=note(1,[])*note(2,True)\nalias[0]=99",
    .expressionArithmetic (.binaryType .mul) "unknown binary op: list * bool", listContents, [1,2], true⟩,
  ⟨"sequence-float-count-is-not-coerced", setup listTarget ++
    "out=note(1,2.0)*note(2,'x')\nalias[0]=99",
    .expressionArithmetic (.binaryType .mul) "unknown binary op: float * string", listContents, [1,2], true⟩,
  ⟨"sequence-distinct-containers-reject-concatenation", setup listTarget ++
    "out=note(1,alias)+note(2,(3,))\nalias[0]=99",
    .expressionArithmetic (.binaryType .add) "unknown binary op: list + tuple", listContents, [1,2], true⟩,
  ⟨"sequence-positive-count-outside-signed-width", setup listTarget ++
    "out=note(1,(1,))*note(2,2147483648)\nalias[0]=99",
    .repeatCountOutOfRange 2147483648, listContents, [1,2], true⟩,
  ⟨"sequence-negative-count-outside-signed-width-before-empty-result", setup listTarget ++
    "out=note(1,-2147483649)*note(2,'x')\nalias[0]=99",
    .repeatCountOutOfRange (-2147483649), listContents, [1,2], true⟩,
  ⟨"sequence-result-limit-retains-rhs-mutation", setup listTarget ++
    "def count():\n  alias[0]=100\n  return note(2,1073741824)\n" ++
    "out=note(1,'x')*count()\nalias[1]=99",
    .sequenceSizeLimit 1073741824, .list [100,8], [1,2], true⟩,
  ⟨"sequence-result-limit-counts-container-slots", setup listTarget ++
    "out=note(1,(1,2))*note(2,536870912)\nalias[0]=99",
    .sequenceSizeLimit 1073741824, listContents, [1,2], true⟩,
  ⟨"sequence-utf8-result-limit-inclusive", setup listTarget ++ "out=len('é'*32768)",
    .published 65536, listContents, [], false⟩]

public def loadedSequenceArithmeticControls : List StoreControl := [
  ⟨"sequence-from-frozen-list-produces-editable-result",
    "load('pkg:frozen-store', imported='items')\n" ++ setup "(imported+[9])*2" ++
    "alias[0]=note(1,99)\nout=len(alias)",
    .published 6, .list [99,8,9,7,8,9], [1], false⟩,
  ⟨"sequence-repetition-keeps-frozen-child-reference", loadedSetup "items" ++
    "holder=note(1,[alias])*2\nholder[1][0]=note(2,100)\nout=len(alias)",
    .guarded true, listContents, [1,2], false⟩]

private def wideStringRepetition := "out=len('é'*32769)"
private def wideStringConcatenation := "out=len(('é'*32768)+'x')"
private def stringAugmentation := "def f(s):\n  s+='b'\n  s*=2\n  return len(s)\nout=f('a')"

public def sequenceArithmeticProfileControls : List (String × String × String × String) := [
  ("sequence-go-allows-wider-utf8-repetition", wideStringRepetition, "publication", "65538"),
  ("sequence-go-allows-wider-utf8-concatenation", wideStringConcatenation, "publication", "65537"),
  ("sequence-go-string-augmentation", stringAugmentation, "publication", "4")]

public def arithmeticExpressionProfileControls : List (String × String × String × String) := [
  ("arithmetic-go-tiny-decimal-outside-checked-budget", "out=7 if 1e-5000 == 0 else 0", "publication", "7")]

private def hugeFloatInput := "huge=(1<<400)<<400<<300\n"
private def floatOverflowMidpoint := "midpoint=((1<<400)<<400<<224)-((1<<400)<<400<<170)\n"

public def floatExpressionControls : List StoreControl := [
  ⟨"float-decimal-addition-rounds-once", setup listTarget ++ "out=0.1+.2",
    .publishedFloat 0x3fd3333333333334, listContents, [], false⟩,
  ⟨"float-mixed-subtraction", setup listTarget ++ "out=3.25-1",
    .publishedFloat 0x4002000000000000, listContents, [], false⟩,
  ⟨"float-mixed-coercion-nearest-even", setup listTarget ++ "out=9007199254740993+0.0",
    .publishedFloat 0x4340000000000000, listContents, [], false⟩,
  ⟨"float-coercion-just-below-overflow-midpoint", setup listTarget ++ floatOverflowMidpoint ++
    "out=(midpoint-1)+0.0", .publishedFloat 0x7fefffffffffffff, listContents, [], false⟩,
  ⟨"float-coercion-overflow-midpoint", setup listTarget ++ floatOverflowMidpoint ++
    "out=0.0-note(1,midpoint)\nalias[0]=99",
    .expressionArithmetic (.floatConversionOverflow ((1 <<< 1024) - (1 <<< 970)))
      "int too large to convert to float", listContents, [1], true⟩,
  ⟨"float-integer-division-converts-separately", setup listTarget ++ "out=9007199254740993/9007199254740992",
    .publishedFloat 0x3ff0000000000000, listContents, [], false⟩,
  ⟨"float-division-rounds-exact-quotient", setup listTarget ++ "out=7/3",
    .publishedFloat 0x4002aaaaaaaaaaab, listContents, [], false⟩,
  ⟨"float-exponent-and-multiplicative-precedence", setup listTarget ++
    "def pick():\n  return note(1,+.5) + note(2,2) / note(3,2.E+0) * note(4,4)\nout=pick()",
    .publishedFloat 0x4012000000000000, listContents, [1,2,3,4], false⟩,
  ⟨"float-gradual-underflow", setup listTarget ++ "out=-2.2250738585072014e-308 * .5",
    .publishedFloat 0x8008000000000000, listContents, [], false⟩,
  ⟨"float-underflow-tie-to-negative-zero", setup listTarget ++ "out=-5e-324 * .5",
    .publishedFloat 0x8000000000000000, listContents, [], false⟩,
  ⟨"float-add-two-negative-zeros", setup listTarget ++ "out=-0.0 + -0.0",
    .publishedFloat 0x8000000000000000, listContents, [], false⟩,
  ⟨"float-finite-operand-overflow-to-infinity", setup listTarget ++ "out=1.7976931348623157e308 * 2",
    .publishedFloat 0x7ff0000000000000, listContents, [], false⟩,
  ⟨"float-divide-by-infinity-keeps-sign", setup listTarget ++ "inf=1e308*2\nout=-2/inf",
    .publishedFloat 0x8000000000000000, listContents, [], false⟩,
  ⟨"float-invalid-infinity-quotient-is-nan", setup listTarget ++ "inf=1e308*2\nout=inf/inf",
    .publishedFloat 0x7ff8000000000000, listContents, [], false⟩,
  ⟨"float-floor-after-quotient-rounding", setup listTarget ++ "out=1.0//0.1",
    .publishedFloat 0x4024000000000000, listContents, [], false⟩,
  ⟨"float-floor-negative-mixed-quotient", setup listTarget ++ "out=-7.5//2",
    .publishedFloat 0xc010000000000000, listContents, [], false⟩,
  ⟨"float-floor-retains-negative-zero", setup listTarget ++ "out=-0.0//2.0",
    .publishedFloat 0x8000000000000000, listContents, [], false⟩,
  ⟨"float-remainder-adjust-to-positive-divisor", setup listTarget ++ "out=-7.5%2",
    .publishedFloat 0x3fe0000000000000, listContents, [], false⟩,
  ⟨"float-remainder-adjust-to-negative-divisor", setup listTarget ++ "out=7%-2.5",
    .publishedFloat 0xbfe0000000000000, listContents, [], false⟩,
  ⟨"float-exact-zero-remainder-keeps-dividend-sign", setup listTarget ++ "out=-4.0%2",
    .publishedFloat 0x8000000000000000, listContents, [], false⟩,
  ⟨"float-remainder-infinite-divisor-adjustment", setup listTarget ++ "inf=1e308*2\nout=-1.0%inf",
    .publishedFloat 0x7ff0000000000000, listContents, [], false⟩,
  ⟨"float-division-zero-keeps-reached-state", setup listTarget ++
    "def rhs():\n  alias[0]=77\n  return note(2,-0.0)\nout=note(1,9)/rhs()+note(3,1)\nalias[1]=99",
    .expressionArithmetic (.zeroDivisor .div) "floating-point division by zero", .list [77,8], [1,2], true⟩,
  ⟨"float-floor-zero-beats-NaN-result", setup listTarget ++
    "inf=1e308*2\nout=note(1,inf-inf)//note(2,0)\nalias[0]=99",
    .expressionArithmetic (.zeroDivisor .floorDiv) "floored division by zero", listContents, [1,2], true⟩,
  ⟨"float-remainder-zero-divisor", setup listTarget ++ "out=note(1,3.0)%note(2,0)\nalias[0]=99",
    .expressionArithmetic (.zeroDivisor .mod) "floating-point modulo by zero", listContents, [1,2], true⟩,
  ⟨"float-coercion-overflow-beats-zero", setup listTarget ++ hugeFloatInput ++
    "out=note(1,huge)/note(2,-0.0)\nalias[0]=99",
    .expressionArithmetic (.floatConversionOverflow (1 <<< 1100)) "int too large to convert to float",
    listContents, [1,2], true⟩,
  ⟨"float-division-converts-left-before-type-error", setup listTarget ++ hugeFloatInput ++
    "out=note(1,huge)/note(2,True)\nalias[0]=99",
    .expressionArithmetic (.floatConversionOverflow (1 <<< 1100)) "int too large to convert to float",
    listContents, [1,2], true⟩,
  ⟨"float-division-converts-left-before-collection-type-error", setup listTarget ++ hugeFloatInput ++
    "out=note(1,huge)/note(2,alias)\nalias[0]=99",
    .expressionArithmetic (.floatConversionOverflow (1 <<< 1100)) "int too large to convert to float",
    listContents, [1,2], true⟩,
  ⟨"float-invalid-left-type-suppresses-right-coercion", setup listTarget ++ hugeFloatInput ++
    "out=note(1,True)/note(2,huge)\nalias[0]=99",
    .expressionArithmetic (.binaryType .div) "unknown binary op: bool / int", listContents, [1,2], true⟩,
  ⟨"float-left-operand-error-skips-right-operand", setup listTarget ++
    "out=len(note(1,9))/note(2,0.0)\nalias[0]=99", .operandFailure, listContents, [1], true⟩,
  ⟨"float-operand-error-beats-coercion-overflow", setup listTarget ++ hugeFloatInput ++
    "out=note(1,huge)/len(note(2,9))\nalias[0]=99",
    .operandFailure, listContents, [1,2], true⟩]

public def bitwiseExpressionControls : List StoreControl := [
  ⟨"bitwise-signed-complement-and-binary-operators", setup listTarget ++
    "out=7 if ~~(-5) == -5 and ~(-9) == 8 and ~0 == -1 and -6 & 3 == 2 and -6 | 3 == -5 " ++
    "and -6 ^ 3 == -7 and -6 & -3 == -8 and -6 | -3 == -1 and -6 ^ -3 == 7 else 0",
    .published 7, listContents, [], false⟩,
  ⟨"bitwise-postfix-and-call-operand-order", setup listTarget ++
    "def pick(x):\n  return ~note(1,[x])[0] & note(2,15) | note(3,16)\nout=pick(2)",
    .published 29, listContents, [1,2,3], false⟩,
  ⟨"bitwise-precedence-and-shift-associativity", setup listTarget ++
    "out=7 if 1 | 0 ^ 1 == 1 and 1 ^ 3 & 1 == 0 and 3 & 1 << 2 == 0 " ++
    "and 2 << 1 + 2 * 3 == 256 and 8 >> 1 << 2 == 16 and not 1 | 2 < 3 and True or False else 0",
    .published 7, listContents, [], false⟩,
  ⟨"bitwise-arithmetic-right-shift", setup listTarget ++
    "out=7 if -7 >> 1 == -4 and -7 << 3 == -56 and 7 >> 1 == 3 and -7 >> 0 == -7 else 0",
    .published 7, listContents, [], false⟩,
  ⟨"bitwise-arbitrary-width-integers", setup listTarget ++
    "wide=1 << 100\n" ++
    "out=7 if wide | 9 == 1267650600228229401496703205385 and -wide & (wide-1) == 0 " ++
    "and (wide | 9) ^ -1 == -(wide+10) and (wide+9) >> 100 == 1 else 0",
    .published 7, listContents, [], false⟩,
  ⟨"bitwise-largest-admitted-shift-counts", setup listTarget ++
    "wide=1 << 511\n" ++
    "out=7 if wide >> 511 == 1 and wide >> 512 == 0 and -3 >> 2147483647 == -1 " ++
    "and 3 >> 2147483647 == 0 else 0",
    .published 7, listContents, [], false⟩,
  ⟨"bitwise-negative-count-preserves-rhs-effects", setup listTarget ++
    "def rhs():\n  alias[0]=77\n  return note(2,-1)\n" ++
    "out=note(1,9) >> rhs() | note(3,99)\nalias[1]=99",
    .expressionArithmetic (.negativeShiftCount (-1)) "negative shift count: -1", .list [77,8], [1,2], true⟩,
  ⟨"bitwise-left-shift-limit-even-for-zero", setup listTarget ++
    "out=note(1,0) << note(2,512)\nalias[0]=99",
    .expressionArithmetic (.leftShiftTooLarge 512) "shift count too large: 512", listContents, [1,2], true⟩,
  ⟨"bitwise-width-error-precedes-left-shift-limit", setup listTarget ++
    "out=note(1,1) << note(2,2147483648)\nalias[0]=99",
    .expressionArithmetic (.shiftCountOutOfRange 2147483648) "2147483648 out of range", listContents, [1,2], true⟩,
  ⟨"bitwise-width-error-precedes-negative-count", setup listTarget ++
    "out=note(1,1) >> note(2,-2147483649)\nalias[0]=99",
    .expressionArithmetic (.shiftCountOutOfRange (-2147483649)) "-2147483649 out of range", listContents, [1,2], true⟩,
  ⟨"bitwise-smallest-signed-count-reaches-negative-check", setup listTarget ++
    "out=note(1,1) >> note(2,-2147483648)\nalias[0]=99",
    .expressionArithmetic (.negativeShiftCount (-2147483648)) "negative shift count: -2147483648",
    listContents, [1,2], true⟩,
  ⟨"bitwise-left-carrier-error-precedes-width-check", setup listTarget ++
    "out=note(1,True) << note(2,2147483648)\nalias[0]=99",
    .expressionArithmetic (.binaryType .shiftLeft) "unknown binary op: bool << int", listContents, [1,2], true⟩,
  ⟨"bitwise-count-type-error", setup listTarget ++
    "out=note(1,1) << note(2,True)\nalias[0]=99",
    .expressionArithmetic (.binaryType .shiftLeft) "got bool, want int", listContents, [1,2], true⟩,
  ⟨"bitwise-complement-type-error", setup listTarget ++
    "out=~note(1,True)\nalias[0]=99",
    .expressionArithmetic (.unaryType .complement) "unknown unary op: ~ bool", listContents, [1], true⟩,
  ⟨"bitwise-rhs-failure-precedes-shift-type-check", setup listTarget ++
    "out=note(1,True) >> len(note(2,9))\nalias[0]=99",
    .operandFailure, listContents, [1,2], true⟩,
  ⟨"bitwise-failed-left-operand-skips-count", setup listTarget ++
    "out=len(note(1,9)) << note(2,-1)\nalias[0]=99",
    .operandFailure, listContents, [1], true⟩]

private def assignmentExpression (text : String) : Option Functions.Lowering.Resolve.SourceExpr := do
  let parsed ← (parseUtf8 text.toUTF8).toOption
  match parsed.toCommands with
  | [.assign "out" expr] => some expr
  | _ => none

example : (match assignmentExpression "out=-f()[0] + 3 * +g() - 4 - 5" with
  | some (.scalarOp (.binary .sub) [
      .scalarOp (.binary .sub) [
        .scalarOp (.binary .add) [
          .scalarOp (.unary .negative) [.index (.call (.scalar (.read "f")) [] [] none none) (.scalar (.int 0))],
          .scalarOp (.binary .mul) [.scalar (.int 3),
            .scalarOp (.unary .positive) [.call (.scalar (.read "g")) [] [] none none]]],
        .scalar (.int 4)], .scalar (.int 5)]) => true
  | _ => false) = true := by decide +kernel

example : (match assignmentExpression "out=8 // 4 * 3 % 5" with
  | some (.scalarOp (.binary .mod) [
      .scalarOp (.binary .mul) [.scalarOp (.binary .floorDiv) [.scalar (.int dividend), .scalar (.int divisor)],
        .scalar (.int factor)], .scalar (.int modulus)]) =>
    dividend == 8 && divisor == 4 && factor == 3 && modulus == 5
  | _ => false) = true := by decide +kernel

example : (match assignmentExpression "out=a + 8 / 4 * 3" with
  | some (.scalarOp (.binary .add) [.scalar (.read "a"),
      .scalarOp (.binary .mul) [.scalarOp (.binary .div) [.scalar (.int 8), .scalar (.int 4)],
        .scalar (.int 3)]]) => true
  | _ => false) = true := by decide +kernel

example : (match assignmentExpression "out=4 if not 1 + 2 < 3 * 4 and True else 5" with
  | some (.conditional (.logical .and (.negate (.compare (.ordered .lt)
      (.scalarOp (.binary .add) [.scalar (.int 1), .scalar (.int 2)])
      (.scalarOp (.binary .mul) [.scalar (.int 3), .scalar (.int 4)]))) (.scalar (.read "True")))
      (.scalar (.int 4)) (.scalar (.int 5))) => true
  | _ => false) = true := by decide +kernel

example : (match assignmentExpression "out=a | b ^ c & d << e + f * ~g[0]" with
  | some (.scalarOp (.binary .bitOr) [.scalar (.read "a"),
      .scalarOp (.binary .bitXor) [.scalar (.read "b"),
        .scalarOp (.binary .bitAnd) [.scalar (.read "c"),
          .scalarOp (.binary .shiftLeft) [.scalar (.read "d"),
            .scalarOp (.binary .add) [.scalar (.read "e"),
              .scalarOp (.binary .mul) [.scalar (.read "f"),
                .scalarOp (.unary .complement) [.index (.scalar (.read "g")) (.scalar (.int 0))]]]]]]]) => true
  | _ => false) = true := by decide +kernel

example : (match assignmentExpression "out=not a >> b << c | d < e and True" with
  | some (.logical .and (.negate (.compare (.ordered .lt)
      (.scalarOp (.binary .bitOr) [
        .scalarOp (.binary .shiftLeft) [
          .scalarOp (.binary .shiftRight) [.scalar (.read "a"), .scalar (.read "b")], .scalar (.read "c")],
        .scalar (.read "d")]) (.scalar (.read "e")))) (.scalar (.read "True"))) => true
  | _ => false) = true := by decide +kernel

public def stringRangeMembershipControls : List StoreControl := [
  ⟨"membership-string-contiguous-utf8", setup listTarget ++
    "def pick():\n  return 7 if note(1,'é🙂') in note(2,'aé🙂z') and 'éz' not in 'é🙂z' else 0\nout=pick()",
    .published 7, listContents, [1,2], false⟩,
  ⟨"membership-string-empty-and-exact-text", setup listTarget ++
    "out=7 if '' in '' and '' in '雪' and '雪' not in '' and 'é' not in 'é' else 0",
    .published 7, listContents, [], false⟩,
  ⟨"membership-range-positive-congruence", setup listTarget ++
    "out=7 if -5 in range(-5,8,3) and 7 in range(-5,8,3) and 8 not in range(-5,8,3) " ++
    "and 2 not in range(-5,8,3) and -8 not in range(-5,8,3) else 0",
    .published 7, listContents, [], false⟩,
  ⟨"membership-range-negative-and-empty", setup listTarget ++
    "out=7 if 10 in range(10,2,-2) and 4 in range(10,2,-2) and 2 not in range(10,2,-2) " ++
    "and 5 not in range(10,2,-2) and 12 not in range(10,2,-2) and 3 not in range(3,3) " ++
    "and 2 not in range(2,9,-1) and 9 not in range(9,2,1) else 0",
    .published 7, listContents, [], false⟩,
  ⟨"membership-range-large-common-width", setup listTarget ++
    "out=7 if note(1,2147483646) in note(2,range(2147483647)) and 2147483647 not in range(2147483647) " ++
    "and -2147483646 in range(0,-2147483648,-2) and -2147483648 not in range(0,-2147483648,-2) else 0",
    .published 7, listContents, [1,2], false⟩,
  ⟨"membership-range-reached-sliced-carrier", setup listTarget ++
    "out=7 if 9 in range(2,12)[1:-1:2][::-1] and 10 not in range(2,12)[1:-1:2][::-1] else 0",
    .published 7, listContents, [], false⟩,
  ⟨"membership-string-wrong-needle", setup listTarget ++
    "out=7 if note(1,1) not in note(2,'') else 0\nalias[0]=99",
    .stringMembershipNeedle, listContents, [1,2], true⟩,
  ⟨"membership-range-wrong-needle", setup listTarget ++
    "def rhs():\n  alias[0]=77\n  return note(2,range(0))\n" ++
    "out=7 if note(1,True) not in rhs() else 0\nalias[1]=99",
    .rangeMembershipNeedle, .list [77,8], [1,2], true⟩]

public def sequenceOrderingControls : List StoreControl := [
  ⟨"ordering-sequence-length-after-prefix", setup listTarget ++
    "out=7 if [] < [None] and [None] > [] and [None] <= [None] and (None,) >= (None,) " ++
    "and (None,) < (None,3) and (1,) > (0,9) else 0",
    .published 7, listContents, [], false⟩,
  ⟨"ordering-equal-dict-prefix-and-skipped-tail", setup listTarget ++
    "out=7 if [{'a':[1]},2,[]] < [{'a':[1]},3,{}] else 0",
    .published 7, listContents, [], false⟩,
  ⟨"ordering-nested-live-list-after-rhs", setup listTarget ++
    "def rhs():\n  alias[0]=2\n  return note(2,[(1,[3,8]),None])\n" ++
    "def pick():\n  return 7 if [(1,note(1,alias)),{}] < rhs() else 0\nout=pick()",
    .published 7, .list [2,8], [1,2], false⟩,
  ⟨"ordering-nested-selected-error-after-rhs", setup listTarget ++
    "def rhs():\n  alias[0]=77\n  return note(2,[(0,True),9])\n" ++
    "out=note(3,7) if note(1,[(0,1),{}]) < rhs() else note(4,0)\nalias[1]=99",
    .mixedOrder, .list [77,8], [1,2], true⟩,
  ⟨"ordering-different-sequence-carriers", setup listTarget ++
    "out=7 if note(1,[1]) < note(2,(1,)) else 0\nalias[0]=99",
    .listTupleOrder, listContents, [1,2], true⟩,
  ⟨"ordering-selected-unequal-dictionaries", setup listTarget ++
    "out=7 if note(1,({'a':0},)) < note(2,({'a':1},)) else 0\nalias[0]=99",
    .dictionaryOrder, listContents, [1,2], true⟩,
  ⟨"ordering-decisive-prefix-skips-cycle", setup listTarget ++
    "def pick():\n  ring=[None]\n  ring[0]=(ring,)\n" ++
    "  return 7 if [0,ring] < [1,ring] and [] < [ring] else 0\nout=pick()",
    .published 7, listContents, [], false⟩,
  ⟨"ordering-reached-cycle-before-length-tie-break", setup listTarget ++
    "def pick():\n  ring=[None]\n  ring[0]=ring\n" ++
    "  return note(1,[[ring]]) < note(2,[[ring,0]])\nout=pick()\nalias[0]=99",
    .comparisonDepth, listContents, [1,2], true⟩]

/-- Pinned Go observations for the source-level differences checked below. -/
public def comparisonProfileControls : List (String × String × String × String) := [
  ("comparison-go-dict-error-is-miss", unhashableMembership, "publication", "7"),
  ("membership-go-range-needle-width", wideRangeMembership, "publication", "0"),
  ("membership-go-raw-byte-fragment", byteFragmentMembership, "publication", "7")]

public def immutableAugmentControls : List StoreControl := [
  ⟨"immutable-augment-local-string", setup listTarget ++
    "def store():\n  text='é'\n  old=text\n  text+=note(1,'雪')\n  text*=note(2,2)\n" ++
    "  reverse=2\n  reverse*=note(3,old)\n  return 7 if text=='é雪é雪' and reverse=='éé' and old=='é' else 0\nout=store()",
    .published 7, listContents, [1,2,3], false⟩,
  ⟨"immutable-augment-local-tuple-alias", setup listTarget ++
    "def store():\n  child=[7]\n  item=(child,)\n  old=item\n" ++
    "  item+=note(1,(child,))\n  item*=note(2,2)\n  item[3][0]=9\n" ++
    "  return 7 if len(item)==4 and len(old)==1 and old[0][0]==9 and item[0][0]==9 else 0\nout=store()",
    .published 7, listContents, [1,2], false⟩,
  ⟨"immutable-augment-indexed-string-saved-value", setup "['é']" ++
    "def rhs():\n  alias[0]='changed'\n  return note(3,'雪')\n" ++
    "note(1,alias)[note(2,0)]+=rhs()\nout=7",
    .published 7, .sequenceContents "[\"é雪\"]", [1,2,3], false⟩,
  ⟨"immutable-augment-indexed-tuple-saved-value", setup "[([7],)]" ++
    "def rhs():\n  alias[0]=([99],)\n  return note(3,2)\n" ++
    "note(1,alias)[note(2,0)]*=rhs()\nalias[0][1][0]=9\nout=7",
    .published 7, .sequenceContents "[([9], [9])]", [1,2,3], false⟩,
  ⟨"immutable-augment-active-dict-write-back", setup "{'k':([7],)}" ++
    runStore "for item in target:\n    note(1,alias)[note(2,'k')]+=note(3,([8],))",
    .guarded false, .sequenceContents "{\"k\": ([7],)}", [1,2,3], true⟩,
  ⟨"immutable-augment-count-checks-and-empty-results", setup listTarget ++
    "def store():\n  text=''\n  text*=2147483648\n  item=()\n  item*=-2147483649\n" ++
    "  negative=(1,)\n  negative*=-2\n  reverse=2\n  reverse*=(7,)\n" ++
    "  return 7 if text=='' and item==() and negative==() and reverse==(7,7) else 0\nout=store()",
    .published 7, listContents, [], false⟩,
  ⟨"immutable-augment-positive-count-outside-int32", setup "['é']" ++
    "note(1,alias)[note(2,0)]*=note(3,2147483648)\nout=7",
    .repeatCountOutOfRange 2147483648, .sequenceContents "[\"é\"]", [1,2,3], false⟩,
  ⟨"immutable-augment-negative-count-outside-int32", setup "[(7,)]" ++
    "note(1,alias)[note(2,0)]*=note(3,-2147483649)\nout=7",
    .repeatCountOutOfRange (-2147483649), .sequenceContents "[(7,)]", [1,2,3], false⟩]

public def frozenImmutableLabel := "pkg:frozen-immutable-augment"
public def frozenImmutableSource := "payload=[7]\nboxed=[(payload,)]"

public def frozenImmutableAugmentControls : List StoreControl := [
  ⟨"immutable-augment-frozen-list-write-back",
    "load('pkg:frozen-immutable-augment', imported='boxed')\n" ++ note ++
      "target=imported\nalias=target\n" ++
      "note(1,alias)[note(2,0)]+=note(3,([8],))\nout=7",
    .guarded true, .sequenceContents "[([7],)]", [1,2,3], false⟩]

private def comprehensionAugment (receiver subscript op rhs : String) : String :=
  comprehensionOperand receiver ++ "[" ++ comprehensionOperand subscript ++ "]" ++ op ++
    comprehensionOperand rhs

private def placedTupleWrite :=
  boxedSetup "[(value,)]" ++
    "def count():\n  value[0]=9\n  return note(3,2)\n" ++
    "def store():\n  for item in target:\n    " ++
    comprehensionAugment "note(1,alias)" "note(2,0)" "*=" "count()" ++
    "\n    break\n  return len(alias[0])\nout=store()"

public def comprehensionAugmentControls : List StoreControl := [
  ⟨"comprehension-augment-indexed-string-captures-old-value", setup "['é']" ++
    "def rhs():\n  alias[0]='changed'\n  return note(3,'雪')\n" ++
    comprehensionAugment "note(1,alias)" "note(2,0)" "+=" "rhs()" ++ "\nout=7",
    .published 7, .sequenceContents "[\"é雪\"]", [1,2,3], false⟩,
  ⟨"comprehension-augment-local-string-repetition", setup listTarget ++
    "def store(text):\n  text *= " ++ comprehensionOperand "note(1,2)" ++
    "\n  return 7 if text=='éé' else 0\nout=store('é')",
    .published 7, listContents, [1], false⟩,
  ⟨"comprehension-augment-local-tuple-shares-child", boxedSetup "[value]" ++
    "def store():\n  item=(value,)\n  old=item\n  item += " ++
    comprehensionOperand "note(1,(value,))" ++ "\n  item *= " ++
    comprehensionOperand "note(2,2)" ++
    "\n  item[3][0]=9\n  return len(item) if len(old)==1 and old[0][0]==9 else 0\nout=store()",
    .published 4, .listValue [.inl 9], [1,2], false⟩,
  ⟨"comprehension-augment-local-list-in-place", setup listTarget ++
    "def store(xs):\n  xs += " ++ comprehensionOperand "note(1,(9,))" ++
    "\n  return len(xs)\nout=store(alias)",
    .published 3, .list [7,8,9], [1], false⟩,
  ⟨"comprehension-augment-indexed-dict-keeps-old-reference", setup dictTarget ++
    "outer={'d':alias}\ndef rhs():\n  outer['d']={}\n  return note(3,{'a':99,'c':10})\n" ++
    comprehensionAugment "note(1,outer)" "note(2,'d')" "|=" "rhs()" ++
    "\nalias['b']=70\nout=outer['d']['c'] if outer['d']['b']==70 else 0",
    .published 10, .dict [("b",70),("a",99),("c",10)], [1,2,3], false⟩,
  ⟨"comprehension-augment-indexed-raw-negative-index", setup "[7]" ++
    "holder=[alias]\ndef rhs():\n  alias[0]=100\n  holder[0]+=[77]\n  return note(3,2)\n" ++
    comprehensionAugment "note(1,alias)" "note(2,-1)" "*=" "rhs()" ++ "\nout=alias[-1]",
    .published 14, .list [100,14], [1,2,3], false⟩,
  ⟨"comprehension-augment-old-read-fails-before-rhs", setup listTarget ++
    comprehensionAugment "note(1,alias)" "note(2,7)" "*=" "note(3,2)" ++ "\nout=note(4,7)",
    .bounds 7 2, listContents, [1,2], true⟩,
  ⟨"comprehension-augment-local-uninitialized-before-rhs", setup listTarget ++ "n=27\n" ++
    runStore ("n += " ++ comprehensionOperand "note(1,9)"),
    .unboundLocal "n", listContents, [], false⟩,
  ⟨"comprehension-augment-rhs-failure-retains-mutation", setup listTarget ++
    "def rhs():\n  alias[0]=100\n  return len(note(3,9))\n" ++
    comprehensionAugment "note(1,alias)" "note(2,0)" "*=" "rhs()" ++ "\nout=note(4,7)",
    .operandFailure, .list [100,8], [1,2,3], true⟩,
  ⟨"comprehension-augment-count-outside-int32", setup "[(7,)]" ++
    comprehensionAugment "note(1,alias)" "note(2,0)" "*=" "note(3,-2147483649)" ++ "\nout=len(alias[0])",
    .repeatCountOutOfRange (-2147483649), .sequenceContents "[(7,)]", [1,2,3], false⟩,
  ⟨"comprehension-augment-tuple-allocation-survives-active-store", placedTupleWrite,
    .guarded false, .sequenceContents "[([9],)]", [1,2,3], true⟩,
  ⟨"comprehension-augment-list-extension-survives-active-store", boxedSetup "[value]" ++
    "def store():\n  for item in target:\n    " ++
    comprehensionAugment "note(1,alias)" "note(2,0)" "+=" "note(3,[9])" ++
    "\n    break\n  return len(value)\nout=store()",
    .guarded false, .listValue [.inl 7,.inl 9], [1,2,3], true⟩]

public def frozenComprehensionAugmentControls : List StoreControl := [
  ⟨"comprehension-augment-frozen-indexed-write", loadedSetup "items" ++
    comprehensionAugment "note(1,alias)" "note(2,0)" "*=" "note(3,2)" ++ "\nout=note(4,7)",
    .guarded true, listContents, [1,2,3], false⟩]

private def mixedUnpackFailure := setup listTarget ++
  "(a, note(a,alias)[note(3,0)], [b,c]) = note(1,[2,9,[10]])\nout=note(9,0)"

private def mixedStoreFailure := setup listTarget ++
  "(a, note(a,alias)[note(3,0)], [b, note(b,alias)[note(5,alias[0])]], tail) = " ++
  "[x for x in note(1,[2,9,[4,11],12])]\nout=note(9,0)"

public def mixedPatternControls : List StoreControl := [
  ⟨"mixed-pattern-snapshots-immediate-aliased-values", setup "[10,20]" ++
    "def payload():\n  return note(1,[target,12])\n" ++
    "[note(2,alias)[note(3,1)], saved], outer = payload()\nout=saved+outer+alias[1]",
    .published 42, .list [10,10], [1,2,3], false⟩,
  ⟨"mixed-pattern-comprehension-rhs-and-local-leaves", setup dictTarget ++
    "def store(xs):\n  i, [selected, note(2,selected)[note(3,i)]] = " ++
    "[x for x in note(1,['c',[xs,90]])]\n  return xs[i]\nout=store(alias)",
    .published 90, .dict [("b",7),("a",8),("c",90)], [1,2,3], false⟩,
  ⟨"mixed-pattern-later-unpack-retains-earlier-writes", mixedUnpackFailure,
    .unpackArity 2 1, .list [9,8], [1,2,3], true⟩,
  ⟨"mixed-pattern-later-store-reads-reached-bindings-and-heap", mixedStoreFailure,
    .bounds 9 2, .list [9,8], [1,2,3,4,5], true⟩,
  ⟨"mixed-pattern-rhs-failure-skips-all-leaves", setup listTarget ++
    "a, note(2,alias)[note(3,0)] = [n if n==1 else len(note(1,9)) for n in [1,2]]\nout=note(9,0)",
    .operandFailure, listContents, [1], true⟩,
  ⟨"mixed-pattern-receiver-failure-skips-its-index", setup listTarget ++
    "a, note(2,alias)[note(3,0)], note(4,[])[0][note(5,0)] = note(1,[8,9,10])\nout=note(9,0)",
    .bounds 0 0, .list [9,8], [1,2,3,4], true⟩,
  ⟨"mixed-pattern-active-write-retains-earlier-child-update", boxedSetup "[value]" ++
    "def store():\n  for item in target:\n" ++
    "    i, [note(2,value)[note(3,i)], note(4,alias)[note(5,i)]] = note(1,(0,[9,value]))\n" ++
    "    break\n  return value[0]\nout=store()",
    .guarded false, .listValue [.inl 9], [1,2,3,4,5], true⟩]

public def frozenMixedPatternControls : List StoreControl := [
  ⟨"mixed-pattern-frozen-write-retains-earlier-store", loadedSetup "items" ++
    "side=[0]\ni, side[i], note(side[i],alias)[note(3,i)] = note(1,[0,9,100])\nout=note(9,0)",
    .guarded true, listContents, [1,9,3], false⟩]

public def comprehensionGeneratorStoreControls : List StoreControl := [
  ⟨"comprehension-generator-first-mixed-enclosing-iterable", setup listTarget ++
    "def run(rows):\n" ++
    "  picked=[rows for (rows,[i,note(2,alias)[note(3,i)]]) in note(1,rows) if note(4,True)]\n" ++
    "  return picked[0]+len(rows)\nout=run([(5,[0,9])])",
    .published 6, .list [9,8], [1,2,3,4], false⟩,
  ⟨"comprehension-generator-later-store-before-guard-and-dict-head", setup dictTarget ++
    "result={note(6,k):note(7,alias[k]) for k in note(1,['b'])\n" ++
    "        for note(3,alias)[note(4,k)] in note(2,[9]) if note(5,True)}\nout=result['b']",
    .published 9, .dict [("b",9),("a",8)], [1,2,3,4,5,6,7], false⟩,
  ⟨"comprehension-generator-nested-unpack-keeps-earlier-store", setup listTarget ++
    "out=[note(9,b) for (i,note(2,alias)[note(3,i)],[b,c]) in note(1,[(0,9,[4])])]",
    .unpackArity 2 1, .list [9,8], [1,2,3], true⟩,
  ⟨"comprehension-generator-reached-store-reads-earlier-writes", setup listTarget ++
    "out=[note(9,i) for (i,alias[i],note(2,alias)[note(3,alias[i])]) in note(1,[(0,9,4)])]",
    .bounds 9 2, .list [9,8], [1,2,3], true⟩,
  ⟨"comprehension-generator-forward-target-read-shadows-global", setup listTarget ++
    "i=0\nout=[note(9,i) for alias[note(2,i)] in note(1,[9]) for i in [1]]",
    .unboundLocal "i", listContents, [1], false⟩,
  ⟨"comprehension-generator-failure-unwinds-both-active-cursors", boxedSetup "[value]" ++
    "picked=[note(4,7) for row in note(1,target) for alias[note(3,0)] in note(2,row)]\nout=picked[0]",
    .guarded false, .listValue [.inl 7], [1,2,3], true⟩]

public def frozenComprehensionGeneratorStoreControls : List StoreControl := [
  ⟨"comprehension-generator-frozen-write-retains-earlier-leaf", loadedSetup "items" ++
    "side=[0]\nout=[note(9,i) for (i,side[i],note(side[i],alias)[note(3,i)]) in note(1,[(0,9,100)])]",
    .guarded true, listContents, [1,9,3], false⟩]

public def mixedForControls : List StoreControl := [
  ⟨"mixed-for-continue-then-break-releases-iterator", setup listTarget ++
    "def run():\n  rows=[(0,(9,1)),(1,(10,2)),(0,(99,3))]\n" ++
    "  for i,[note(2,alias)[note(3,i)],tag] in note(1,rows):\n" ++
    "    note(4,tag)\n    if i==0:\n      continue\n    break\n    note(9,0)\n" ++
    "  rows[0]=note(5,False)\n  return i+tag\nout=run()",
    .published 3, .list [9,10], [1,2,3,4,2,3,4,5], false⟩,
  ⟨"mixed-for-simple-subscript-with-placed-iterable", setup dictTarget ++
    "def run():\n  for alias[note(2,'b')] in [x for x in note(1,[9,10])]:\n" ++
    "    note(3,alias['b'])\n  return alias['b']\nout=run()",
    .published 10, .dict [("b",10),("a",8)], [1,2,3,2,3], false⟩,
  ⟨"mixed-for-return-propagates-and-releases-iterator", setup listTarget ++
    "side=[0]\ndef run():\n  for side[note(2,0)] in note(1,alias):\n" ++
    "    return note(3,side[0])\n  return note(9,0)\nout=run()\nalias[0]=note(4,42)",
    .published 7, .list [42,8], [1,2,3,4], false⟩,
  ⟨"mixed-for-name-leaf-shadows-iterable", setup listTarget ++
    "rows=[(0,9)]\ndef run():\n  for rows,alias[note(2,0)] in note(1,rows):\n" ++
    "    note(9,0)\n  return 0\nout=run()",
    .unboundLocal "rows", listContents, [], false⟩,
  ⟨"mixed-for-bind-error-keeps-earlier-store-and-skips-body", setup listTarget ++
    "def run():\n  for a,note(a,alias)[note(3,0)],[b,c] in note(1,[(2,9,[10])]):\n" ++
    "    note(9,0)\n  return 0\nout=run()",
    .unpackArity 2 1, .list [9,8], [1,2,3], false⟩,
  ⟨"mixed-for-active-write-retains-earlier-target-effects", setup "[(0,9,100)]" ++
    "def run():\n  side=[0]\n  for i,side[i],note(side[i],alias)[note(3,i)] in note(1,alias):\n" ++
    "    note(4,side[0])\n  return side[0]\nout=run()",
    .guarded false, .sequenceContents "[(0, 9, 100)]", [1,9,3], true⟩]

public def frozenMixedForControls : List StoreControl := [
  ⟨"mixed-for-frozen-write-retains-earlier-target-effects", loadedSetup "items" ++
    "def run():\n  side=[0]\n  for i,side[i],note(side[i],alias)[note(3,i)] in note(1,[(0,9,100)]):\n" ++
    "    note(4,side[0])\n  return side[0]\nout=run()",
    .guarded true, listContents, [1,9,3], false⟩]

private def immutableAugmentSize : StoreControl :=
  ⟨"immutable-augment-utf8-byte-limit", setup "['é']" ++
    "note(1,alias)[note(2,0)]*=note(3,32769)\nout=7 if len(target[0])==65538 else 0",
    .sequenceSizeLimit 65538, .sequenceContents "[\"é\"]", [1,2,3], false⟩

public def immutableAugmentProfileControls : List (String × String × String × String) :=
  [(immutableAugmentSize.name, immutableAugmentSize.source, "publication", "7")]

private def int (n : Int) : Lists.Value := .scalar (.int n)

-- Each event stores the previous event chain alongside the new marker.
private def trace (state : State) : Nat → Lists.Value → Option (List Int)
  | 0, _ => none
  | _ + 1, .scalar (.int 0) => some []
  | fuel + 1, .tuple address => do
    let some ⟨.tuple [prior, .scalar (.int marker)] _, _⟩ := state.heap[address]? | none
    return (← trace state fuel prior) ++ [marker]
  | _ + 1, _ => none

private def listMatches (state : State) (address : Lists.Address) (values : List Lists.Value) (frozen : Bool) : Bool :=
  state.heap[address]? == some ⟨.list values, frozen⟩

private def dictMatches (state : State) (address : Lists.Address)
    (entries : List (Lists.Value × Lists.Value)) (frozen : Bool) : Bool :=
  match state.heap[address]? with
  | some ⟨.dict actual, locked⟩ =>
    locked == frozen && actual.map (fun entry => (entry.key, entry.value)) == entries
  | _ => false

private def number : Int ⊕ UInt64 → Lists.Value :=
  Sum.elim int fun bits => .scalar (.float bits)

-- Render only the carriers observed by the sequence fixtures.
private def sequenceContents (state : State) : Nat → Lists.Value → Option String
  | 0, _ => none
  | _ + 1, .scalar (.int value) => some (toString value)
  | _ + 1, .string text => some (reprStr text)
  | fuel + 1, .list address => do
    let some ⟨.list fields, _⟩ := state.heap[address]? | none
    return "[" ++ String.intercalate ", " (← fields.mapM (sequenceContents state fuel)) ++ "]"
  | fuel + 1, .tuple address => do
    let some ⟨.tuple fields _, _⟩ := state.heap[address]? | none
    let suffix := if fields.length = 1 then ",)" else ")"
    return "(" ++ String.intercalate ", " (← fields.mapM (sequenceContents state fuel)) ++ suffix
  | fuel + 1, .dict address => do
    let some ⟨.dict entries, _⟩ := state.heap[address]? | none
    let rendered ← entries.mapM fun entry => do
      return (← sequenceContents state fuel entry.key) ++ ": " ++ (← sequenceContents state fuel entry.value)
    return "{" ++ String.intercalate ", " rendered ++ "}"
  | _, _ => none

private def targetMatches (state : State) (target : Lists.Value) (expected : StoreTarget)
    (frozen : Bool) (value : Option Lists.Value) : Bool :=
  match target, expected with
  | .list address, .list values => listMatches state address (values.map int) frozen
  | .dict address, .dict entries =>
    dictMatches state address (entries.map fun (key, value) => (.string key, int value)) frozen
  | .list address, .numericList values => listMatches state address (values.map number) frozen
  | .dict address, .numericDict entries =>
    dictMatches state address (entries.map fun (key, value) => (.string key, number value)) frozen
  | .list address, .listValue values =>
    match value with
    | some (.list payload) =>
      listMatches state address [.list payload] frozen &&
        listMatches state payload (values.map (Sum.elim int Lists.Value.string)) frozen
    | _ => false
  | .dict address, .dictValue key values =>
    match value with
    | some (.list payload) =>
      dictMatches state address [(.string key, .list payload)] frozen &&
        listMatches state payload (values.map (Sum.elim int Lists.Value.string)) frozen
    | _ => false
  | target@(.list address), .sequenceContents text | target@(.dict address), .sequenceContents text =>
    (state.heap[address]?.map Lists.Cell.frozen == some frozen) &&
      sequenceContents state 8 target == some text
  | _, _ => false

private def errorMatches (target : Lists.Value) (value : Option Lists.Value)
    (result : StoreResult) (actual : Lists.Error) : Bool :=
  match result, actual with
  | .operandFailure, .builtinType .len (.scalar (.int 9)) => true
  | .invalidReceiver, .assignmentTarget | .indexType, .indexType | .unhashableKey, .unhashableKey (.list _) => true
  | .bounds want size, .indexRange actual length => actual == want && length == size
  | .unpackArity want got, .unpackArity arity actual => arity == want && actual == got
  | .sliceTarget, .sliceTarget | .zeroSliceStride, .zeroSliceStride => true
  | .sliceStartType, .sliceStartType (.scalar (.bool true))
  | .sliceStopType, .sliceStopType (.scalar (.bool true))
  | .sliceStrideType, .sliceStrideType (.scalar (.bool true)) => true
  | .mixedOrder, .comparisonType (.scalar (.int 1)) (.scalar (.bool true)) => true
  | .listTupleOrder, .comparisonType (.list _) (.tuple _) => true
  | .dictionaryOrder, .comparisonType (.dict _) (.dict _) => true
  | .comparisonDepth, .comparisonDepth => true
  | .scalarMembershipTarget, .membershipTarget (.scalar (.int 2)) => true
  | .stringMembershipNeedle, .stringMembershipNeedle (.scalar (.int 1)) => true
  | .rangeMembershipNeedle, .rangeMembershipNeedle (.scalar (.bool true)) => true
  | .missingKey want, .missingKey (.string actual) => actual == want
  | .additionFailure want, .integerAddType (.scalar (.int old)) (.scalar (.bool true)) => old == want
  | .unboundLocal name, .uninitialized slot => slot == Modules.fileSlot name
  | .zeroDivisor want, .augmentedArithmetic (.zeroDivisor actual) => actual == want.binaryOp
  | .expressionArithmetic want _, .scalarOperation actual => actual == want
  | .augmentedArithmetic want _, .augmentedArithmetic actual => actual == want
  | .repeatCountOutOfRange want, .repeatCountOutOfRange actual => actual == want
  | .sequenceSizeLimit want, .sequenceSizeLimit actual => actual == want
  | .listSubtraction, .augmentedType .sub (.list address) (.scalar (.int 9)) => value == some (.list address)
  | .dictionaryUnionType, .augmentedType .bitOr (.dict address) (.scalar (.int 3)) => target == .dict address
  | .immutableTuple, .assignmentTarget => true
  | .guarded true, .frozen address | .guarded false, .activeIteration address => target.address? == some address
  | .guardedValue true, .frozen address | .guardedValue false, .activeIteration address =>
    value.bind Lists.Value.address? == some address
  | _, _ => false

private def caller : State :=
  ({ heap := #[⟨.list [int 63], false⟩], iterators := [0] } : State).write (globalSlot "marker") (int 42)

private def reached (control : StoreControl) (source : Modules.Source)
    (outcome : Modules.Result Modules.Published) (initiallyFrozen : Bool)
    (entry : State := caller) : Bool := Id.run do
  let final := match outcome with
    | .ok _ state | .error _ state => state
  let frame := { final with slots := (Modules.enter source entry).slots }
  let .ok target := frame.bindingValue (globalSlot "target") | return false
  let .ok (.list events) := frame.bindingValue (globalSlot "events") | return false
  let some ⟨.list [history], _⟩ := final.heap[events]? | return false
  let restored := final.iterators == [0] &&
    (final.bindingValue (globalSlot "marker")).toOption == some (int 42)
  let sameAlias := (frame.bindingValue (globalSlot "alias")).toOption == some target
  let payload := (frame.bindingValue (globalSlot "value")).toOption
  let publishes (published : Modules.Published) (value : Lists.Value) :=
    published.exports.lookup "out" == some value && published.exports.lookup "target" == some target &&
      published.exports.lookup "alias" == some target && targetMatches final target control.target true payload
  let agrees := match control.expected, outcome with
    | .published value, .ok published _ => publishes published (int value)
    | .publishedFloat bits, .ok published _ => publishes published (.scalar (.float bits))
    | expected, .error (.runtime error) _ =>
      errorMatches target payload expected error && targetMatches final target control.target initiallyFrozen payload &&
        (frame.bindingValue (globalSlot "out")).toOption.isNone
    | _, _ => false
  return restored && sameAlias && agrees && trace final (control.events.length + 2) history == some control.events

private def runPlain (control : StoreControl) : Bool := Id.run do
  let .ok parsed := parseUtf8 control.source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  return reached control resolved.source
    (Modules.initializeModule resolved.program (fun _ => none) resolved.source caller) false

private def runFrozenWith (label producer : String) (control : StoreControl) : Bool := Id.run do
  let sources : Array Loader.TextEntry :=
    #[⟨producer.toUTF8, []⟩, ⟨control.source.toUTF8, [(label, 0)]⟩]
  let .ok prepared := Loader.prepare sources | return false
  let some consumer := prepared.manifest[1]? | return false
  match prepared.load 1 ⟨caller, []⟩ with
  | .error (.initialization 1 error) session =>
    return session.cache.map Prod.fst == [0] && reached control consumer.source (.error error session.runtime) true
  | _ => return false

private def runFrozen := runFrozenWith frozenStoreLabel frozenStoreSource

private def runLoadedModuleIndex (control : StoreControl) (preload : Bool) : Bool := Id.run do
  let sources : Array Loader.TextEntry :=
    #[⟨frozenStoreSource.toUTF8, []⟩, ⟨control.source.toUTF8, [(frozenStoreLabel, 0)]⟩]
  let .ok prepared := Loader.prepare sources | return false
  let some consumer := prepared.manifest[1]? | return false
  let cold : Modules.Loader.Session := ⟨caller, []⟩
  let start ← if preload then
    match prepared.load 0 cold with
    | .ok _ next => pure next
    | .error .. => return false
    else pure cold
  let result := prepared.load 1 start
  let session := match result with
    | .ok _ session | .error _ session => session
  let some dependency := session.cache.lookup 0 | return false
  let importName := match control.target with
    | .dict _ | .numericDict _ => "table"
    | _ => "items"
  let some imported := dependency.exports.lookup importName | return false
  let frame := { session.runtime with slots := (Modules.enter consumer.source start.runtime).slots }
  let importMatches := (frame.bindingValue (Modules.fileSlot "imported")).toOption == some imported &&
    targetMatches session.runtime imported
      (if importName = "table" then dictContents else listContents) true none
  let cached := !preload || (start.cache.lookup 0).map Modules.Published.exports == some dependency.exports
  return importMatches && cached && match result with
    | .ok published next =>
      next.cache.map Prod.fst == [1,0] &&
        (next.cache.lookup 1).map Modules.Published.exports == some published.exports &&
        (published.exports.lookup "imported").isNone &&
        reached control consumer.source (.ok published next.runtime) false start.runtime
    | .error (.initialization 1 error) next =>
      next.cache.map Prod.fst == [0] &&
        (frame.bindingValue (globalSlot "target")).toOption == some imported &&
        reached control consumer.source (.error error next.runtime) true start.runtime
    | .error .. => false

#guard mixedForControls.all runPlain && frozenMixedForControls.all runFrozen

#guard comprehensionGeneratorStoreControls.all runPlain
#guard frozenComprehensionGeneratorStoreControls.all runFrozen

#guard mixedPatternControls.all runPlain && frozenMixedPatternControls.all runFrozen

private def reachedMixedNames (source : String) (expected : List (String × Option Int)) : Bool := Id.run do
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let .error (.runtime _) final :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { final with slots := (Modules.enter resolved.source caller).slots }
  return expected.all fun (name, value) =>
    (frame.bindingValue (globalSlot name)).toOption == value.map int

#guard reachedMixedNames mixedUnpackFailure [("a", some 2), ("b", none), ("c", none)]
#guard reachedMixedNames mixedStoreFailure [("a", some 2), ("b", some 4), ("tail", none)]

private def mixedPatternApplications : Bool := Id.run do
  let .ok parsed := parseUtf8 "(a, row()[key()]) = payload()".toUTF8 | return false
  let [command] := parsed.commands | return false
  let some root := command.application | return false
  return root.callee.start.byte == 20 && command.nestedCalls.map (·.callee.start.byte) == [4,10]

#guard mixedPatternApplications

#guard immutableAugmentControls.all runPlain && runPlain immutableAugmentSize
#guard frozenImmutableAugmentControls.all (runFrozenWith frozenImmutableLabel frozenImmutableSource)

#guard comprehensionAugmentControls.all runPlain && frozenComprehensionAugmentControls.all runFrozen

-- The fresh tuple is still allocated after the failing source-level write.
-- Its two fields share the original child cell, which the RHS has updated.
#guard (Id.run do
  let .ok parsed := parseUtf8 placedTupleWrite.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let .error (.runtime (.activeIteration outer)) final :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { final with slots := (Modules.enter resolved.source caller).slots }
  let .ok (.list child) := frame.bindingValue (globalSlot "value") | return false
  let some ⟨.list [.tuple old], false⟩ := final.heap[outer]? | return false
  return old + 1 < final.heap.size &&
    final.heap[old]? == some ⟨.tuple [.list child] none, false⟩ &&
    final.heap.back? == some ⟨.tuple [.list child, .list child] none, false⟩ &&
    listMatches final child [int 9] false && final.iterators == caller.iterators : Bool)

-- The failed commit retains both RHS allocations and the fresh concatenation cell.
private def retainedTupleWrite (frozen : Bool) : Bool :=
  let binding := globalSlot "target"
  let initial : State :=
    { heap := #[⟨.list [int 7], frozen⟩, ⟨.tuple [.list 0] none, frozen⟩, ⟨.list [.tuple 1], frozen⟩]
      bindings := fun key => if key = binding then some (.list 2) else none
      iterators := if frozen then [] else [2] }
  let receiver : Functions.Lowering.Expr := .atom (.read (.bound binding))
  let subscript : Functions.Lowering.Expr := .atom (.scalar (.int 0))
  let rhs : Functions.Lowering.Expr := .tuple [.list [.atom (.scalar (.int 8))]]
  match Functions.runChecked #[] (.augmentIndexExpr .add receiver subscript rhs) initial with
  | .ok (.error error reached) =>
    error == (if frozen then .frozen 2 else .activeIteration 2) &&
      reached.heap == initial.heap ++ #[
        ⟨.list [int 8], false⟩, ⟨.tuple [.list 3] none, false⟩,
        ⟨.tuple [.list 0, .list 3] none, false⟩] &&
      reached.iterators == initial.iterators
  | _ => false

#guard retainedTupleWrite true && retainedTupleWrite false

-- Unit repetition is a fresh outer tuple. A rejected bound or count
-- leaves the reached carrier unchanged, even while its child is iterated.
#guard
  let state : State :=
    { heap := #[⟨.list [int 7], false⟩, ⟨.tuple [.list 0] none, true⟩], iterators := [0] }
  match Functions.applyAugmented .mul (.tuple 1) (int 1) state,
      Functions.applyAugmented .mul (int 65537) (.tuple 1) state,
      Functions.applyAugmented .mul (.tuple 1) (.scalar (.bool true)) state with
  | .ok (.tuple 2) result, .error (.sequenceSizeLimit 65537) bounded,
    .error (.augmentedType .mul (.tuple 1) (.scalar (.bool true))) badType =>
    result.heap == state.heap.push ⟨.tuple [.list 0] none, false⟩ &&
      result.iterators == [0] && bounded.heap == state.heap && badType.heap == state.heap
  | _, _, _ => false

#guard subscriptControls.all runPlain && frozenStoreControls.all runFrozen
#guard comprehensionStoreControls.all runPlain
#guard addIndexControls.all runPlain && frozenAddIndexControls.all runFrozen
#guard indexedArithmeticControls.all runPlain && frozenIndexedArithmeticControls.all runFrozen
#guard nameAugmentControls.all runPlain && frozenNameAugmentControls.all runFrozen
#guard moduleIndexedControls.all runPlain
#guard numericAugmentControls.all runPlain
#guard dictionaryUnionControls.all runPlain
#guard (loadedModuleIndexedControls ++ loadedNumericAugmentControls ++ loadedSequenceArithmeticControls ++
    loadedDictionaryUnionControls).all fun control =>
  runLoadedModuleIndex control false && runLoadedModuleIndex control true
#guard subscriptReadControls.all runPlain
#guard sliceReadControls.all runPlain
#guard comparisonControls.all runPlain
#guard stringRangeMembershipControls.all runPlain
#guard sequenceOrderingControls.all runPlain
#guard arithmeticExpressionControls.all runPlain
#guard sequenceArithmeticControls.all runPlain

-- The sequence primitive allocates only the result cell, even for frozen
-- sources and an active iterator. A rejected size allocates no result.
#guard
  let state : State :=
    { heap := #[⟨.list [int 7], true⟩, ⟨.tuple [.list 0] none, true⟩], iterators := [0] }
  match (Lists.ScalarOp.binary .add).apply [.list 0, .list 0] state,
      (Lists.ScalarOp.binary .mul).apply [.tuple 1, int 2] state,
      (Lists.ScalarOp.binary .mul).apply [.tuple 1, int 65537] state with
  | .ok (.list 2) lists, .ok (.tuple 2) tuples, .error (.sequenceSizeLimit 65537) failed =>
    decide (lists.heap = state.heap.push ⟨.list [int 7, int 7], false⟩) &&
      decide (tuples.heap = state.heap.push ⟨.tuple [.list 0, .list 0] none, false⟩) &&
      decide (failed.heap = state.heap) &&
      lists.iterators == [0] && tuples.iterators == [0] && failed.iterators == [0]
  | _, _, _ => false

#guard floatExpressionControls.all runPlain
#guard bitwiseExpressionControls.all runPlain
#guard [deepOrdinaryUnion, deepInPlaceUnion].all fun text =>
  match runUtf8 text.toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (int 403)
  | _ => false

#guard match runUtf8 "out=1e-5000".toUTF8 with
  | .error (.frontend ⟨.invalidFloat, _⟩) => true
  | _ => false

#guard match runUtf8 wideStringRepetition.toUTF8, runUtf8 wideStringConcatenation.toUTF8,
    runUtf8 stringAugmentation.toUTF8 with
  | .ok (.error (.runtime (.sequenceSizeLimit 65538)) _),
    .ok (.error (.runtime (.sequenceSizeLimit 65537)) _),
    .ok (.ok published _) => published.exports.lookup "out" == some (int 4)
  | _, _, _ => false
#guard match runUtf8 unhashableMembership.toUTF8 with
  | .ok (.error (.runtime (.unhashableKey (.list _))) _) => true
  | _ => false
#guard match runUtf8 byteFragmentMembership.toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (int 7)
  | _ => false
#guard match runUtf8 wideSubscript.toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (int 0)
  | _ => false
#guard match runUtf8 incompleteUTF8Subscript.toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (int 1)
  | _ => false

private def publishesInt (source : String) (result : Int) : Bool :=
  match runUtf8 source.toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (int result)
  | _ => false

#guard publishesInt wideSliceStart 0 && publishesInt wideSliceStride 1
#guard publishesInt wideRangeMembership 7
#guard publishesInt incompleteUTF8Slice 1

private def sliceHeapIdentity : Bool := Id.run do
  let .ok (.ok published state) := runUtf8 sliceFreshness.source.toUTF8 | return false
  let some (.list target) := published.exports.lookup "target" | return false
  let some (.list copy) := published.exports.lookup "copy" | return false
  let some (.list empty) := published.exports.lookup "empty" | return false
  let some (.list empty2) := published.exports.lookup "empty2" | return false
  let some (.list value) := published.exports.lookup "value" | return false
  let some (.tuple whole) := published.exports.lookup "whole" | return false
  let some (.tuple part) := published.exports.lookup "part" | return false
  let some ⟨.tuple [.list original] _, true⟩ := state.heap[whole]? | return false
  let some ⟨.tuple [.list selected] _, true⟩ := state.heap[part]? | return false
  return target != copy && empty != empty2 && whole != part &&
    original == value && selected == value &&
    listMatches state empty [] true && listMatches state empty2 [] true

#guard sliceHeapIdentity

private def normalizedPostfixRead : Bool := Id.run do
  let .ok parsed := parseUtf8 "# 雪\r\nout=f()[g()](h())[i()]".toUTF8 | return false
  let [command] := parsed.commands | return false
  match command.command with
  | .assign "out" (.index (.call
      (.index (.call (.scalar (.read "f")) [] [] none none)
        (.call (.scalar (.read "g")) [] [] none none))
      [.call (.scalar (.read "h")) [] [] none none] [] none none)
      (.call (.scalar (.read "i")) [] [] none none)) =>
    return command.application.isNone && command.nestedCalls.length == 5
  | _ => return false

#guard normalizedPostfixRead

private def normalizedPostfixSlice : Bool := Id.run do
  let .ok parsed := parseUtf8 "# 雪\r\nout=f()[g():][::-1][h():i():j()]".toUTF8 | return false
  let [command] := parsed.commands | return false
  match command.command with
  | .assign "out" (.slice (.slice (.slice (.call (.scalar (.read "f")) [] [] none none)
      (some (.call (.scalar (.read "g")) [] [] none none)) none none)
      none none (some (.scalar (.int (-1)))))
      (some (.call (.scalar (.read "h")) [] [] none none))
      (some (.call (.scalar (.read "i")) [] [] none none))
      (some (.call (.scalar (.read "j")) [] [] none none))) =>
    return command.application.isNone && command.nestedCalls.length == 5
  | _ => return false

#guard normalizedPostfixSlice

private def normalizedStore : Bool := Id.run do
  let .ok parsed := parseUtf8 "def f():\n  receive()[key()] = rhs()".toUTF8 | return false
  let [command] := parsed.commands | return false
  match command.command with
  | .define "f" _ (.setIndex (.call (.scalar (.read "receive")) [] [] none none)
      (.call (.scalar (.read "key")) [] [] none none) (.call (.scalar (.read "rhs")) [] [] none none)) =>
    return command.applications.map (fun app => app.span.start.column) == [3, 13, 22]
  | _ => return false

#guard normalizedStore

private def normalizedNumericAugmentation : Bool :=
  match parseUtf8 "def f(n):\n  (n)^=2\nxs=[1]\n(xs[0])/=3".toUTF8 with
  | .ok parsed => match parsed.toCommands with
    | [.define "f" _ (.augmentName .bitXor "n" (.scalar (.int 2))), .assign "xs" _,
        .augmentIndex .div (.scalar (.read "xs")) (.scalar (.int 0)) (.scalar (.int 3))] => true
    | _ => false
  | .error _ => false

example : normalizedNumericAugmentation = true := by decide +kernel

/-- Boundary controls paired with pinned Go syntax acceptance. -/
public def subscriptAssignmentSyntax : List (String × String × Bool × Bool) := [
  ("name-module-augmented-outside-profile", "n=1\nn+=2", true, false),
  ("subscript-mixed-pattern", "def f(xs):\n  a,xs[0]=(1,2)", true, true),
  ("subscript-field-outside-profile", "def f(xs):\n  xs.field=2", true, false),
  ("slice-too-many-colons", "out=xs[:::]", false, false),
  ("subscript-missing-key-expression", "def f(xs):\n  xs[]=2", false, false)]

#guard subscriptAssignmentSyntax.all fun (_, source, _, accepts) => (frontendDiagnostic source).isNone == accepts
#guard (frontendDiagnostic moduleNameDivision).isSome
/-- Go parses these targets and rejects them in resolution. Lean rejects them at intake. -/
public def sliceTargetControls : List (String × String) := [
  ("comprehension-slice-target-rejected", "xs=[0]\nout=[1 for xs[:1] in [[9]]]"),
  ("for-slice-target-rejected", "def f(xs):\n  for xs[:1] in [[9]]:\n    pass"),
  ("slice-function-target-rejected", "def f(xs):\n  xs[:1]=2"),
  ("slice-module-target-rejected", "xs=[1]\nxs[:]=[2]"),
  ("slice-augmented-target-rejected", "def f(xs):\n  (xs[:]) += [2]")]

#guard sliceTargetControls.all fun (_, source) => (frontendDiagnostic source).isSome

public def comparisonSyntaxControls : List (String × String) := [
  ("comparison-chain-mixed-order-and-membership", "out=1 < 2 in [2]"),
  ("comparison-chain-membership-and-equality", "out=1 in [1] == True"),
  ("comparison-chain-negated-membership", "def f(xs):\n  return 1 not in xs <= 2")]

#guard comparisonSyntaxControls.all fun (_, source) =>
  (frontendDiagnostic source).map Diagnostic.kind == some .chainedComparison

private def comparisonPrecedence : Bool := Id.run do
  let .ok parsed := parseUtf8 "out=7 if not a in xs and b not in ys or c < d else 0".toUTF8 | return false
  let [command] := parsed.commands | return false
  match command.command with
  | .assign "out" (.conditional (.logical .or
      (.logical .and (.negate (.compare .mem (.scalar (.read "a")) (.scalar (.read "xs"))))
        (.compare .notMem (.scalar (.read "b")) (.scalar (.read "ys"))))
      (.compare (.ordered .lt) (.scalar (.read "c")) (.scalar (.read "d"))))
      (.scalar (.int 7)) (.scalar (.int 0))) => return true
  | _ => return false

#guard comparisonPrecedence

end Silmaril.Languages.Starlark.Frontend.Module
