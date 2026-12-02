module

public import Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Checks

namespace Silmaril.Languages.Starlark.Frontend.Module

private def setup :=
  "# 雪\nevents=[0]\ndef mark(n, x):\n  events[0]=events[0], n\n  return x\n"

private def success := setup ++
  "def make(x):\n" ++
  "  return {mark(1,x+1):mark(2,7), mark(3,(x,)):mark(4,8), mark(5,'雪'+''):mark(6,9),}\n" ++
  "d=[make(1)][0]\nout=d[2]+d[(1.0,)]+d['雪'] if list(d)==[2,(1,),'雪'] else 0"

private def failure (entry : String) :=
  setup ++ "out={mark(1,1):mark(2,7), " ++ entry ++
    ", mark(5,2):mark(6,11)}\nmarker=mark(9,99)"

private def duplicate := failure "mark(3,1.0):mark(4,[8])"
private def unhashable := failure "mark(3,[]):mark(4,8)"
private def valueError := failure "mark(3,[]):len(mark(4,9))"
private def keyError := failure "len(mark(3,9)):mark(4,8)"
private def firstKeyError :=
  setup ++ "out={len(mark(1,9)):mark(2,7)}\nmarker=mark(9,99)"

private def eventsText (marks : List Int) : String :=
  marks.foldl (fun history mark => s!"({history}, {mark})") "0"

/-- Identical UTF-8 sources, final observations and reached effects for the pinned oracle. -/
public def dictionaryDisplayControls : List (String × String × String × String × String) := [
  ("dict-computed-keys", success, "publication", "24", eventsText [1,2,3,4,5,6]),
  ("dict-duplicate-numeric-key", duplicate, "runtime", "duplicate key: 1.0", eventsText [1,2,3,4]),
  ("dict-unhashable-key-after-value", unhashable, "runtime", "unhashable type: list", eventsText [1,2,3,4]),
  ("dict-value-error-before-hashing", valueError, "runtime", "len: value of type int has no len", eventsText [1,2,3,4]),
  ("dict-key-error-before-value", keyError, "runtime", "len: value of type int has no len", eventsText [1,2,3]),
  ("dict-first-key-error", firstKeyError, "runtime", "len: value of type int has no len", eventsText [1])]

private def integer (value : Int) : Lists.Value := .scalar (.int value)

private def eventHistory (state : Lists.State) : Nat → Lists.Value → Option String
  | _, .scalar (.int 0) => some "0"
  | fuel + 1, .tuple address => do
    let some ⟨.tuple [previous, .scalar (.int mark)] _, _⟩ := state.heap[address]? | none
    return s!"({← eventHistory state fuel previous}, {mark})"
  | _, _ => none

private def sourceFrame (source : String) (state : Lists.State) : Option Lists.State := do
  let parsed ← (parseUtf8 source.toUTF8).toOption
  let resolved ← (Modules.Resolve.resolve parsed.toCommands).toOption
  return { state with slots := (Modules.enter resolved.source {}).slots }

private def observedEvents (frame : Lists.State) : Option String := do
  let .ok (.list address) := frame.bindingValue (Modules.globalSlot "events") | none
  let some ⟨.list [last], _⟩ := frame.heap[address]? | none
  eventHistory frame 6 last

private def heapRows (state : Lists.State) : List (List (Lists.Value × Lists.Value)) :=
  state.heap.toList.filterMap fun cell => match cell.contents with
    | .dict entries => some (entries.map fun entry => (entry.key, entry.value))
    | _ => none

#guard match runUtf8 success.toUTF8 with
  | .ok (.ok published state) =>
    published.exports.lookup "out" == some (integer 24) &&
    ((sourceFrame success state).bind observedEvents) == some (eventsText [1,2,3,4,5,6]) &&
    match heapRows state with
    | [[(key, first), (.tuple address, second), (text, third)]] =>
      key == integer 2 && first == integer 7 && second == integer 8 &&
        text == .string "雪" && third == integer 9 &&
        match state.heap[address]? with
        | some ⟨.tuple [item] _, true⟩ => item == integer 1
        | _ => false
    | _ => false
  | _ => false

private def checkFailure (source : String) (marks : List Int)
    (rows : List (Lists.Value × Lists.Value)) (extraLists : List (List Lists.Value))
    (expected : Lists.Error → Bool) : Bool :=
  match runUtf8 source.toUTF8 with
  | .ok (.error (.runtime error) state) =>
    let lists := state.heap.toList.filterMap fun cell =>
      match cell.contents with | .list values => some values | _ => none
    match sourceFrame source state with
    | some frame =>
      expected error && observedEvents frame == some (eventsText marks) &&
        heapRows state == [rows] && lists.drop 1 == extraLists &&
        (frame.bindingValue (Modules.globalSlot "out")).toOption.isNone &&
        (frame.bindingValue (Modules.globalSlot "marker")).toOption.isNone
    | none => false
  | _ => false

private def accepted : List (Lists.Value × Lists.Value) := [(integer 1, integer 7)]
private def lenError : Lists.Error → Bool
  | .builtinType .len (.scalar (.int 9)) => true
  | _ => false

#guard checkFailure duplicate [1,2,3,4] accepted [[integer 8]]
  (fun | .duplicateKey (.scalar (.float bits)) => bits == 0x3ff0000000000000 | _ => false)
#guard checkFailure unhashable [1,2,3,4] accepted [[]]
  (fun | .unhashableKey (.list _) => true | _ => false)
#guard checkFailure valueError [1,2,3,4] accepted [[]] lenError
#guard checkFailure keyError [1,2,3] accepted [] lenError
#guard checkFailure firstKeyError [1] [] [] lenError

/-- Dictionary grammar and the existing direct spread boundary. -/
public def dictionaryDisplaySyntax : List (String × String × DiagnosticKind × Bool) := [
  ("dict-display-missing-colon", "out={1 2}", .expected "':'", false),
  ("dict-display-double-comma", "out={1:2,,}", .expected "an expression", false),
  ("dict-comprehension-outside-profile", "out={f(x): x for x in xs}", .unsupported .collection, true),
  ("dict-display-computed-direct-keyword-spread", "out=f(**{id('k'):1})", .unsupported .spreadKey, true),
  ("dict-display-not-a-positional-spread", "out=f(*{1:2})", .unsupported .callArguments, true)]

#guard dictionaryDisplaySyntax.all fun (_, source, expected, _) =>
  (frontendDiagnostic source).map Diagnostic.kind == some expected

private def sourceApplications : Option (List Nat) := do
  let parsed ← (parseUtf8 "# 雪\r\nout={f():g(),\r\n  h():i(),}".toUTF8).toOption
  let [command] := parsed.commands | none
  let .assign "out" (.dict [
    (.call (.scalar (.read "f")) [] [] none none, .call (.scalar (.read "g")) [] [] none none),
    (.call (.scalar (.read "h")) [] [] none none, .call (.scalar (.read "i")) [] [] none none)
  ]) := command.command | none
  if command.application.isSome then none
  else some (command.nestedCalls.map fun call => call.callee.start.byte)

#guard sourceApplications == some [12,16,24,28]

end Silmaril.Languages.Starlark.Frontend.Module
