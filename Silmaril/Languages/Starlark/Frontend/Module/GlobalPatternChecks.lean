module

public import Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Checks
import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Modules (globalSlot)

private def cleanPublication :=
  "# 鍵\r\nfirst, [middle, _private] = [74], [1,[73]]; out=len(first)\r\n"

private def unpackError := "marker, [b,c], d = [70], [6], [71]\nout=99"
private def rhsError := "marker, [b,c], d = [70], len(6), [71]\nout=99"

public def patternProducerLabel := "pkg:patterns"
public def patternProducer := "payload=[7]"
private def loadPrefix := "load('pkg:patterns', imported='payload')\n"

public def patternLoadCollision :=
  loadPrefix ++ "out, [imported] = 1, [len(0)]"

/-- Shared direct-module results. Collision checks run before failing operands. -/
public def globalPatternControls : List Control := [
  ⟨"module-pattern-order-and-publication", cleanPublication, .exportedInt 1⟩,
  ⟨"module-pattern-empty-and-singleton", "[] = ()\n() = []\n[out,] = (7,)", .exportedInt 7⟩,
  ⟨"module-pattern-dictionary-key-order", "(key,other) = {'z':1,'aa':2}\nout=len(key)", .exportedInt 1⟩,
  ⟨"module-pattern-forward-global", "out=b\na,[b]=(1,[2])", .uninitializedGlobal "b"⟩,
  ⟨"module-pattern-own-rhs-global", "a,[b]=(1,[b])\nout=a", .uninitializedGlobal "b"⟩,
  ⟨"module-pattern-duplicate-leaf", "x,[x]=(len(0),[2])\nout=7", .bindingCollision "x"⟩,
  ⟨"module-pattern-existing-global", "x=1\n(out,[x]) = 2,[len(0)]", .bindingCollision "x"⟩,
  ⟨"module-pattern-existing-definition", "def x():\n  return 1\n[x,out]=(2,7)", .bindingCollision "x"⟩,
  ⟨"module-pattern-later-global", "(x,[out]) = 1,[7]\nx=len(0)", .bindingCollision "x"⟩,
  ⟨"module-pattern-nested-unpack-failure", unpackError, .unpackArity 2 1⟩,
  ⟨"module-pattern-rhs-failure", rhsError, .integerHasNoLength⟩]

#guard globalPatternControls.all fun control => decide (observe control.source = some control.expected)
#guard observe patternLoadCollision == some (.bindingCollision "imported")

public def globalPatternSyntax : List (String × String × Bool × Bool) := [
  ("module-pattern-bare-target-trailing-comma", "a,b, = (1,2)", false, false),
  ("module-pattern-bare-rhs-trailing-comma", "(a,b) = 1,2,", false, false),
  ("module-pattern-index-leaf", "xs=[0]\n[a,xs[0]]=(1,2)", true, true),
  ("module-pattern-field-leaf-outside-profile", "xs=[0]\n(a,xs.field)=(1,2)", true, false),
  ("module-pattern-load-after-pattern", "a,[imported]=1,[2]\n" ++ loadPrefix, true, false)]

#guard globalPatternSyntax.all fun (_, source, _, accepts) => (frontendDiagnostic source).isNone == accepts
#guard (frontendDiagnostic ("a,[imported]=1,[2]\n" ++ loadPrefix)).map Diagnostic.kind ==
  some (.unsupported .lateLoad)

private def int (n : Int) : Lists.Value := .scalar (.int n)

private def singletonLists (state : Lists.State) : List (Int × Bool) :=
  state.heap.toList.filterMap fun cell => match cell.contents with
    | .list [.scalar (.int value)] => some (value, cell.frozen)
    | _ => none

private def caller : Lists.State :=
  ({ heap := #[⟨.list [int 63], false⟩], iterators := [0] } : Lists.State).write (globalSlot "marker") (int 42)

private def restored (state : Lists.State) : Bool :=
  state.iterators == [0] && (state.bindingValue (globalSlot "marker")).toOption == some (int 42)

-- A public value and an unexported global are both frozen at publication.
#guard match (parseUtf8 cleanPublication.toUTF8).toOption, runUtf8 cleanPublication.toUTF8 with
  | some parsed, .ok (.ok published state) =>
    Modules.Resolve.globalNames parsed.toCommands == ["first", "middle", "_private", "out"] &&
      published.exports.map Prod.fst == ["first", "middle", "out"] &&
      singletonLists state == [(74, true), (73, true)]
  | _, _ => false

private def uninitialized (state : Lists.State) (names : List String) : Bool :=
  names.all fun name => match state.bindingValue (globalSlot name) with
    | .error (.uninitialized slot) => slot == globalSlot name
    | _ => false

private def failure (text : String) (error : Lists.Error) (lists : List (Int × Bool))
    (checkMarker : Lists.State → Bool) : Bool := Id.run do
  let .ok parsed := parseUtf8 text.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let outcome := Modules.initializeModule resolved.program (fun _ => none) resolved.source caller
  let .error (.runtime actual) final := outcome | return false
  let reached := { final with slots := (Modules.enter resolved.source caller).slots }
  return restored final && actual == error && singletonLists final == lists &&
    checkMarker reached && uninitialized reached ["b", "c", "d", "out"]

#guard failure unpackError (.unpackArity 2 1) [(63, false), (70, false), (6, false), (71, false)]
    (fun reached => match reached.bindingValue (globalSlot "marker") with
      | .ok (.list address) => reached.heap[address]? == some ⟨.list [int 70], false⟩
      | _ => false) &&
  failure rhsError (.builtinType .len (int 6)) [(63, false), (70, false)]
    (fun reached => uninitialized reached ["marker"])

public inductive PatternLoadObservation where
  | shared | nestedFailure
  deriving DecidableEq

public structure PatternLoadControl where
  name : String
  source : String
  expected : PatternLoadObservation

public def patternLoadControls : List PatternLoadControl := [
  ⟨"loaded-module-pattern-shared", loadPrefix ++
    "def pack(value):\n  return (value,[value])\nout, [alias] = pack([imported])", .shared⟩,
  ⟨"loaded-module-pattern-partial", loadPrefix ++
    "marker, [b,c], d = len([70]), [imported], len([71])\nout=99", .nestedFailure⟩]

private def textGraph (text : String) : Array Loader.TextEntry :=
  #[⟨patternProducer.toUTF8, []⟩, ⟨text.toUTF8, [(patternProducerLabel, 0)]⟩]

private def cachedProducer (session : Modules.Loader.Session) : Option Lists.Address := do
  let published ← session.cache.lookup 0
  let some (.list address) := published.exports.lookup "payload" | none
  return address

private def loaded (control : PatternLoadControl) (preload : Bool) : Bool := Id.run do
  let .ok prepared := Loader.prepare (textGraph control.source) | return false
  let some consumer := prepared.manifest[1]? | return false
  let seed : Modules.Loader.Session := ⟨caller, []⟩
  let some before := (if preload then
      match prepared.load 0 seed with
      | .ok _ session => some session
      | .error .. => none
    else some seed) | return false
  let keepsProducer (after : Modules.Loader.Session) : Bool :=
    match cachedProducer after with
    | some address =>
      (!preload || cachedProducer before == some address) &&
        after.runtime.heap[address]? == some ⟨.list [int 7], true⟩ && restored after.runtime
    | none => false
  match control.expected, prepared.load 1 before with
  | .shared, .ok published after =>
    match published.exports.lookup "out", cachedProducer after with
    | some (.list address), some imported =>
      keepsProducer after && after.cache.map Prod.fst == [1, 0] &&
        published.exports.map Prod.fst == ["pack", "out", "alias"] &&
        published.exports.lookup "alias" == some (.list address) &&
        after.runtime.heap[address]? == some ⟨.list [.list imported], true⟩
    | _, _ => false
  | .nestedFailure, .error (.initialization 1 (.runtime (.unpackArity 2 1))) after =>
    let reached := { after.runtime with slots := (Modules.enter consumer.source before.runtime).slots }
    keepsProducer after && after.cache.map Prod.fst == [0] &&
      (reached.bindingValue (globalSlot "marker")).toOption == some (int 1) &&
      uninitialized reached ["b", "c", "d", "out"] &&
      singletonLists after.runtime == [(63, false), (7, true), (70, false), (71, false)]
  | _, _ => false

#guard patternLoadControls.all fun control => loaded control false && loaded control true

#guard match Loader.prepare (textGraph patternLoadCollision) with
  | .error (.intake 1 (.validation (.validation (.bindingCollision "imported")))) => true
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module
