module

public import Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Checks

namespace Silmaril.Languages.Starlark.Frontend.Module

open Modules (globalSlot fileSlot)

private def setup :=
  "# 雪\nevents=[0]\ndef mark(n, value):\n  events[0]=events[0], n\n  return value\n"

private def listScope := setup ++
  "x=[2,3]\npairs=[(x,y) for x in mark(1,x) if mark(2,x)\n" ++
  "       for y in mark(3,[x,0]) if mark(4,y)]\n" ++
  "out=7 if x==[2,3] and pairs==[(2,2),(3,3)] else 0"

private def dictionaryReturn := setup ++
  "def collect(xs):\n  items=[n for (n,ok) in xs if ok]\n" ++
  "  return {mark(5,v%2):mark(6,v) for v in items}\n" ++
  "d=collect([(1,True),(4,False),(2,True),(3,True)])\n" ++
  "out=d[1]*10+d[0] if list(d)==[1,0] else 0"

private def dictionaryAssignment :=
  "d={x:x+1 for x in (1,2) if x>1}\nout=d[2]"

private def dictFailure (key value : String) :=
  setup ++ "source=[1,2,3]\nout={" ++ key ++ ":" ++ value ++
    " for x in source}\nmarker=mark(9,99)"

private def keyFailure :=
  dictFailure "mark(10+x,x) if x==1 else len(mark(10+x,9))" "mark(20+x,x+6)"
private def valueFailure :=
  dictFailure "mark(10+x,x if x==1 else [])" "mark(20+x,x+6) if x==1 else len(mark(20+x,9))"
private def unhashable := dictFailure "mark(10+x,x if x==1 else [])" "mark(20+x,x+6)"

private def laterIterableFailure := setup ++
  "out=[mark(30+x,y) for x in mark(1,[1,2,3])\n" ++
  "     for y in (mark(10+x,[x]) if x==1 else len(mark(10+x,9))) if mark(20+x,True)]\n" ++
  "marker=mark(9,99)"

private def firstIterableFailure := setup ++
  "out=[mark(2,x) for x in len(mark(1,9))]\nmarker=mark(9,99)"

private def forwardRead := setup ++
  "z=[8]\nout=[mark(3,8) for x in mark(1,[1]) for y in mark(2,z) for z in [2]]"

private def binderLeak := "items=[x for x in [2]]\nout=x"

private def freshRevisit := setup ++
  "def run():\n  for source in [[1],[0]]:\n" ++
  "    seen=[y for x in source if mark(x,x) or y for y in [2]]\n" ++
  "    mark(10+seen[0],0)\n  return seen[0]\nout=run()"

private def historyText (marks : List Int) : String :=
  marks.foldl (fun history mark => s!"({history}, {mark})") "0"

private def lenErrorMessage := "len: value of type int has no len"

/-- Same-source Go observations; the revisit case intentionally has a different Lean result. -/
public def comprehensionControls : List (String × String × String × String × String) := [
  ("comprehension-list-scope-and-clause-order", listScope, "publication", "7", historyText [1,2,3,4,4,2,3,4,4]),
  ("comprehension-function-list-and-dict-return", dictionaryReturn, "publication", "32", historyText [5,6,5,6,5,6]),
  ("comprehension-module-dict-assignment", dictionaryAssignment, "publication", "3", ""),
  ("comprehension-dict-key-failure", keyFailure, "runtime", lenErrorMessage, historyText [11,21,12]),
  ("comprehension-dict-value-before-hash-error", valueFailure, "runtime", lenErrorMessage, historyText [11,21,12,22]),
  ("comprehension-dict-unhashable-after-value", unhashable, "runtime", "unhashable type: list", historyText [11,21,12,22]),
  ("comprehension-later-iterable-failure", laterIterableFailure, "runtime", lenErrorMessage, historyText [1,11,21,31,12]),
  ("comprehension-first-iterable-failure", firstIterableFailure, "runtime", lenErrorMessage, historyText [1]),
  ("comprehension-later-binder-shadows-enclosing", forwardRead, "runtime",
    "local variable z referenced before assignment", historyText [1]),
  ("comprehension-binder-does-not-leak", binderLeak, "validation", "undefined: x", ""),
  ("comprehension-go-reuses-locals-on-revisit", freshRevisit, "publication", "2", historyText [1,12,0,12])]

private def int (value : Int) : Lists.Value := .scalar (.int value)

private def history (state : Lists.State) : Nat → Lists.Value → Option String
  | _, .scalar (.int 0) => some "0"
  | fuel + 1, .tuple address => do
    let some ⟨.tuple [previous, .scalar (.int mark)] _, _⟩ := state.heap[address]? | none
    return s!"({← history state fuel previous}, {mark})"
  | _, _ => none

private def sourceFrame (source : String) (state : Lists.State) : Option Lists.State := do
  let parsed ← (parseUtf8 source.toUTF8).toOption
  let resolved ← (Modules.Resolve.resolve parsed.toCommands).toOption
  return { state with slots := (Modules.enter resolved.source {}).slots }

private def observesEvents (frame : Lists.State) (marks : List Int) : Bool := Id.run do
  let .ok (.list address) := frame.bindingValue (globalSlot "events") | return false
  let some ⟨.list [last], _⟩ := frame.heap[address]? | return false
  return history frame marks.length last == some (historyText marks)

private def published (source : String) (value : Int) (marks : List Int) : Bool :=
  match runUtf8 source.toUTF8 with
  | .ok (.ok output state) =>
    output.exports.lookup "out" == some (int value) &&
      (marks.isEmpty || ((sourceFrame source state).any (observesEvents · marks)))
  | _ => false

#guard published listScope 7 [1,2,3,4,4,2,3,4,4]
#guard published dictionaryReturn 32 [5,6,5,6,5,6]
#guard published dictionaryAssignment 3 []
#guard observe binderLeak == some (.undefinedName "x")

private def failureState (source : String) (marks : List Int)
    (matchesError : Lists.Error → Bool) : Option Lists.State := do
  let .ok (.error (.runtime error) state) := runUtf8 source.toUTF8 | none
  let frame ← sourceFrame source state
  if matchesError error && observesEvents frame marks && state.iterators.isEmpty &&
      (frame.bindingValue (globalSlot "out")).toOption.isNone &&
      (frame.bindingValue (globalSlot "marker")).toOption.isNone then some state
  else none

private def lenError : Lists.Error → Bool
  | .builtinType .len (.scalar (.int 9)) => true
  | _ => false

private def dictionaryPrefix (state : Lists.State) : Bool :=
  let tables := state.heap.toList.filterMap fun cell => match cell.contents with
    | .dict entries => some (entries.map fun entry => (entry.key, entry.value))
    | _ => none
  tables == [[(int 1, int 7)]]

private def lists (state : Lists.State) : List (List Lists.Value) :=
  state.heap.toList.filterMap fun cell => match cell.contents with
    | .list values => some values
    | _ => none

#guard (failureState keyFailure [11,21,12] lenError).any dictionaryPrefix
#guard (failureState valueFailure [11,21,12,22] lenError).any dictionaryPrefix
#guard (failureState unhashable [11,21,12,22]
  (fun | .unhashableKey (.list _) => true | _ => false)).any dictionaryPrefix
#guard (failureState laterIterableFailure [1,11,21,31,12] lenError).any fun state =>
  (lists state).drop 1 == [[int 1], [int 1, int 2, int 3], [int 1]]
#guard (failureState firstIterableFailure [1] lenError).any fun state =>
  (lists state).drop 1 == [[]]
#guard (failureState forwardRead [1]
  (fun | .uninitialized slot => slot == fileSlot "z" | _ => false)).isSome
#guard (failureState freshRevisit [1,12,0]
  (fun | .uninitialized slot => slot == fileSlot "y" | _ => false)).isSome

private def lexicalLayout : Bool := Id.run do
  let source := "x=[2]\nout=[y for x in x if x for y in [x] if y]"
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok compiled := Modules.Resolve.resolve parsed.toCommands | return false
  let [_, .exec (.assignCompExpr "out" (.list plan))] := compiled.source.commands | return false
  let .atom (.read (.bound first)) := plan.iterable | return false
  let .filter (.atom (.read (.bound guardX)))
      (.forIn (.name next) (.list [.atom (.read (.bound fromX))])
        (.filter (.atom (.read (.bound guardY))) (.yield (.atom (.read (.bound headY)))))) :=
    plan.rest | return false
  return compiled.source.globals == ["x", "out"] &&
    plan.locals == [fileSlot "x", fileSlot "y"] && first == globalSlot "x" &&
    guardX == fileSlot "x" && fromX == fileSlot "x" &&
    next == fileSlot "y" && guardY == fileSlot "y" && headY == fileSlot "y"

#guard lexicalLayout

private def locatedCalls : Option (List Nat) := do
  let parsed ← (parseUtf8 "# 雪\r\nout={k(x):v(y)\r\n  for x in f() if p(x)\r\n  for y in g(x) if q(y)}".toUTF8).toOption
  let [command] := parsed.commands | none
  if command.application.isSome then none
  else some (command.nestedCalls.map fun call => call.callee.start.byte)

#guard locatedCalls == some [12,17,34,41,58,66]

/-- Syntax acceptance or a checked profile rejection, with the pinned Go parse decision. -/
public def comprehensionSyntax : List (String × String × DiagnosticKind × Bool) := [
  ("comprehension-missing-in", "out=[x for x [2]]", .unsupported .subscript, false),
  ("comprehension-bare-tuple-iterable", "out=[x for x in 1,2]", .expected "']', 'for' or 'if'", false),
  ("comprehension-trailing-comma", "out={x:x for x in [2],}", .expected "'}', 'for' or 'if'", false),
  ("comprehension-nested-argument", "out=len([x for x in [2]])", .unsupported .comprehensionPosition, true),
  ("comprehension-nested-dict-value", "out={1:{x:x for x in [2]}}", .unsupported .comprehensionPosition, true),
  ("comprehension-nested-iterable", "out=[x for x in [y for y in [2]]]", .unsupported .comprehensionPosition, true),
  ("comprehension-root-subscript-store", "d=[None]\nd[0]=[x for x in [2]]",
    .unsupported .comprehensionPosition, true)]

#guard comprehensionSyntax.all fun (_, source, expected, _) =>
  (frontendDiagnostic source).map Diagnostic.kind == some expected

end Silmaril.Languages.Starlark.Frontend.Module
