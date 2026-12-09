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

private def nestedHead := setup ++
  "x=[[2,3],[4]]\npairs=([[ [mark(x,x) for x in mark(1,x)], x] for x in x])\n" ++
  "out=7 if pairs==[[[2,3],[2,3]],[[4],[4]]] and x==[[2,3],[4]] else 0"

private def nestedClauses := setup ++
  "x=[1,2,3]\npairs=[(x,y) for x in ([v for v in mark(1,x)])\n" ++
  "       if ([t for t in mark(10+x,[x]) if t%2])\n" ++
  "       for y in ([y for y in mark(20+x,[x+1])])]\n" ++
  "out=7 if pairs==[(1,2),(3,4)] and x==[1,2,3] else 0"

private def nestedDictionary := setup ++
  "d={([mark(10+x,x%2) for k in [0]])[0]:\n" ++
  "   ([mark(20+x,x) for k in [0]])[0] for x in [1,2,3]}\n" ++
  "out=d[1]*10+d[0] if list(d)==[1,0] else 0"

private def nestedCall := setup ++
  "def take(value, extra):\n  return value[0][0]+extra[0]\n" ++
  "def run(xs):\n  return take(([mark(1,x) for x in xs],), extra=([mark(2,x) for x in xs])[1:])\n" ++
  "out=run([3,4])"

private def placedConditional := setup ++
  "d={([k for k in [1]])[0]: (([mark(1,x) for x in [7]] or [mark(3,x) for x in [0]])\n" ++
  "     if ([mark(2,x) for x in [1]]) else [mark(4,x) for x in [0]])}\nout=d[1][0]"

private def nestedValueFailure := setup ++
  "out={mark(10+x,x): [mark(30+x,y)\n" ++
  "      for y in (mark(20+x,[x]) if x==1 else len(mark(20+x,9)))] for x in [1,2,3]}\n" ++
  "marker=mark(9,99)"

private def nestedKeyFailure := setup ++
  "out={([len(mark(10+x,9)) for y in [1]])[0]:mark(20+x,x) for x in [1,2]}\n" ++
  "marker=mark(9,99)"

private def nestedRevisit := setup ++
  "nested=[[v for x in [outer] if mark(x,x) or v for v in [7]] for outer in [1,0]]\n" ++
  "out=nested[0][0]+nested[1][0]"

/-- Shared UTF-8 controls for recursively placed comprehensions, and one pinned Go separation. -/
public def recursiveComprehensionControls : List (String × String × String × String × String) := [
  ("comprehension-grouped-nested-head", nestedHead, "publication", "7", historyText [1,2,3,1,4]),
  ("comprehension-nested-clause-operands", nestedClauses, "publication", "7", historyText [1,11,21,12,13,23]),
  ("comprehension-nested-dictionary-heads", nestedDictionary, "publication", "32", historyText [11,21,12,22,13,23]),
  ("comprehension-placed-call-tuple-and-slice", nestedCall, "publication", "7", historyText [1,1,2,2]),
  ("comprehension-placed-dict-display-and-branch", placedConditional, "publication", "7", historyText [2,1]),
  ("comprehension-nested-first-iterable-error", nestedValueFailure, "runtime", lenErrorMessage,
    historyText [11,21,31,12,22]),
  ("comprehension-nested-key-skips-value", nestedKeyFailure, "runtime", lenErrorMessage, historyText [11]),
  ("comprehension-go-reuses-nested-locals", nestedRevisit, "publication", "14", historyText [1,0])]

#guard published nestedHead 7 [1,2,3,1,4]
#guard published nestedClauses 7 [1,11,21,12,13,23]
#guard published nestedDictionary 32 [11,21,12,22,13,23]
#guard published nestedCall 7 [1,1,2,2]
#guard published placedConditional 7 [2,1]

private def privateTables (state : Lists.State) : List (List Lists.Entry) :=
  state.heap.toList.filterMap fun cell => match cell.contents with
    | .dict entries => some entries
    | _ => none

#guard (failureState nestedValueFailure [11,21,31,12,22] lenError).any fun state =>
  match privateTables state with
  | [[entry]] =>
    entry.key == int 1 && (lists state).getLast? == some [] &&
    match entry.value.address?.bind (state.heap[·]?) with
    | some ⟨.list [item], false⟩ => item == int 1
    | _ => false
  | _ => false

#guard (failureState nestedKeyFailure [11] lenError).any fun state =>
  match privateTables state with | [[]] => true | _ => false

private def nestedRevisitFailed : Bool := Id.run do
  let matchesError : Lists.Error → Bool := fun
    | .uninitialized slot => slot == fileSlot "v"
    | _ => false
  let some state := failureState nestedRevisit [1,0] matchesError | return false
  let some frame := sourceFrame nestedRevisit state | return false
  return (frame.bindingValue (globalSlot "nested")).toOption.isNone

#guard nestedRevisitFailed

private def nestedLayout : Bool := Id.run do
  let .ok parsed := parseUtf8 "x=[[1]]\nout=([[x for x in x] for x in x])".toUTF8 | return false
  let .ok compiled := Modules.Resolve.resolve parsed.toCommands | return false
  let [_, .exec (.assignCompExpr "out" expression)] := compiled.source.commands | return false
  let .listComprehension locals (.name outer)
      (.plain (.atom (.read (.bound first)))) (.yield (.list inner)) := expression | return false
  let .atom (.read (.bound nestedFirst)) := inner.iterable | return false
  let .yield (.atom (.read (.bound nestedHead))) := inner.rest | return false
  return compiled.source.globals == ["x", "out"] && first == globalSlot "x" &&
    locals == [fileSlot "x"] && outer == fileSlot "x" && nestedFirst == fileSlot "x" &&
    inner.locals == [fileSlot "x"] && nestedHead == fileSlot "x"

#guard nestedLayout

private def placedArithmetic := setup ++
  "out=(+([mark(1,x) for x in [5]])[0] - (-([mark(2,x) for x in [3]])[0])\n" ++
  "     + (~([mark(3,x) for x in [2]])[0]))"

private def placedMembership := setup ++
  "out=7 if (not (1 in [mark(1,x) for x in [2]]) and\n" ++
  "  (False and [mark(9,x) for x in [8]] or True)) else 0"

private def reachedComparison := setup ++
  "shared=[1]\ndef update(v):\n  shared[0]=v\n  return v\n" ++
  "out=7 if ([mark(1,shared) for z in [0]])[0]==[mark(2,update(2)) for z in [0]] else 0"

private def arithmeticFailure := setup ++
  "out=([mark(1,x) for x in [5]])[0] // ([mark(2,x) for x in [0]])[0]\nmarker=mark(9,99)"

private def operatorOperandFailure := setup ++
  "out=([len(mark(1,9)) for x in [0]])[0] < ([mark(2,x) for x in [8]])[0]\nmarker=mark(9,99)"

private def spreadSetup := setup ++ "def pick(a,b=0,c=0):\n  return a+10*b+100*c\n"

private def placedSpreads := spreadSetup ++
  "out=[mark(1,pick)][0](mark(2,1), *[mark(3,x) for x in [2]],\n" ++
  "  **{mark(4,'c'):mark(5,x) for x in [3]})"

private def spreadOperandFailure := spreadSetup ++
  "out=pick(*[mark(1,x) for x in [7]], **{mark(2,'c'):len(mark(3,9)) for x in [0]})\n" ++
  "marker=mark(9,99)"

private def spreadExpansionFailure := spreadSetup ++
  "out=pick(*[mark(1,x) for x in [7]][0], **[mark(2,x) for x in [8]][0])\nmarker=mark(9,99)"

private def namedAndStar := spreadSetup ++
  "out=pick(b=[mark(1,x) for x in [7]][0], *[mark(2,x) for x in [8]])"

private def placedControl := setup ++
  "def run(xs):\n  total=0\n  if [mark(1,x) for x in xs]:\n    total=10\n  else:\n    total=99\n" ++
  "  for x in [mark(2,k) for k in xs]:\n    if not [mark(3,y) for y in [x] if y%2]:\n      continue\n" ++
  "    total+=x\n    if x>2:\n      break\n  return total\nout=run([2,3,5])"

private def controlOperandFailure := setup ++
  "def run():\n  for x in [len(mark(1,9)) for x in [1]]:\n    mark(2,x)\n  return 0\n" ++
  "out=run()\nmarker=mark(9,99)"

/-- Pinned Go observations for placed operators, spreads and suite control. -/
public def placedOperandControls : List (String × String × String × String × String) := [
  ("comprehension-placed-arithmetic", placedArithmetic, "publication", "5", historyText [1,2,3]),
  ("comprehension-placed-membership-short-circuit", placedMembership, "publication", "7", historyText [1]),
  ("comprehension-placed-reached-comparison", reachedComparison, "publication", "7", historyText [1,2]),
  ("comprehension-placed-arithmetic-error", arithmeticFailure, "runtime", "floored division by zero", historyText [1,2]),
  ("comprehension-placed-operator-operand-error", operatorOperandFailure, "runtime", lenErrorMessage, historyText [1]),
  ("comprehension-placed-spreads", placedSpreads, "publication", "321", historyText [1,2,3,4,5]),
  ("comprehension-placed-spread-operand-error", spreadOperandFailure, "runtime", lenErrorMessage, historyText [1,2,3]),
  ("comprehension-placed-spread-expansion-error", spreadExpansionFailure, "runtime",
    "argument after ** must be a mapping", historyText [1,2]),
  ("comprehension-placed-named-before-star", namedAndStar, "publication", "78", historyText [1,2]),
  ("comprehension-placed-control", placedControl, "publication", "13", historyText [1,1,1,2,2,2,3]),
  ("comprehension-placed-control-operand-error", controlOperandFailure, "runtime", lenErrorMessage, historyText [1])]

#guard published placedArithmetic 5 [1,2,3]
#guard published placedMembership 7 [1]
#guard published reachedComparison 7 [1,2]
#guard published placedSpreads 321 [1,2,3,4,5]
#guard published namedAndStar 78 [1,2]
#guard published placedControl 13 [1,1,1,2,2,2,3]

#guard (failureState arithmeticFailure [1,2]
  (fun | .scalarOperation (.zeroDivisor .floorDiv) => true | _ => false)).any fun state =>
  (lists state).drop 1 == [[int 5], [int 5], [int 0], [int 0]]
#guard (failureState operatorOperandFailure [1] lenError).any fun state =>
  (lists state).drop 1 == [[], [int 0]]
#guard (failureState spreadOperandFailure [1,2,3] lenError).isSome
#guard (failureState spreadExpansionFailure [1,2]
  (fun | .invalidStarStar => true | _ => false)).isSome
#guard (failureState controlOperandFailure [1] lenError).isSome

private def expressionStatements := setup ++
  "[mark(1,k) for k in [7,8]]\ndef run():\n  mark(3,[mark(2,k) for k in [0]])\n  return 7\nout=run()"

private def failedExpressionStatement := setup ++
  "[mark(1,k) if k==1 else len(mark(2,9)) for k in [1,2]]\nout=mark(9,99)"

private def destructured := setup ++
  "[a,(b,c)]=[mark(1,k) for k in [7,(8,9)]]\n" ++
  "def run():\n  d,e=[mark(2,k) for k in [a,c]]\n  return d+e+b\nout=run()"

private def failedDestructuringRhs := setup ++
  "a,b=[mark(1,k) if k==1 else len(mark(2,9)) for k in [1,2]]\nout=mark(9,99)"

private def partialDestructuring := setup ++
  "[a,[b,c],d]=[mark(1,k) for k in [7,[8],9]]\nout=mark(9,99)"

/-- Same-source observations include just the reached bindings relevant to unpacking. -/
public def comprehensionStatementControls :
    List (String × String × String × String × String × List (String × Option Int)) := [
  ("comprehension-expression-statements", expressionStatements, "publication", "7", historyText [1,1,2,3],
    [("k", none)]),
  ("comprehension-expression-statement-error", failedExpressionStatement, "runtime", lenErrorMessage,
    historyText [1,2], [("k", none)]),
  ("comprehension-destructuring", destructured, "publication", "24", historyText [1,1,2,2],
    [("a", some 7), ("b", some 8), ("c", some 9), ("k", none)]),
  ("comprehension-destructuring-rhs-error", failedDestructuringRhs, "runtime", lenErrorMessage,
    historyText [1,2], [("a", none), ("b", none)]),
  ("comprehension-destructuring-partial-unpack", partialDestructuring, "runtime",
    "too few values to unpack (got 1, want 2)", historyText [1,1,1],
    [("a", some 7), ("b", none), ("c", none), ("d", none)])]

#guard published expressionStatements 7 [1,1,2,3]
#guard published destructured 24 [1,1,2,2]
#guard (failureState failedExpressionStatement [1,2] lenError).any fun state =>
  (lists state).drop 1 == [[int 1], [int 1, int 2]]

private def reachedBindings (source : String) (state : Lists.State)
    (bindings : List (String × Option Int)) : Bool :=
  (sourceFrame source state).any fun frame =>
    bindings.all fun (name, value) =>
      (frame.bindingValue (globalSlot name)).toOption == value.map int

#guard (failureState failedDestructuringRhs [1,2] lenError).any fun state =>
  (lists state).drop 1 == [[int 1], [int 1, int 2]] &&
    reachedBindings failedDestructuringRhs state [("a", none), ("b", none)]
#guard (failureState partialDestructuring [1,1,1]
  (fun | .unpackArity 2 1 => true | _ => false)).any fun state =>
  reachedBindings partialDestructuring state [("a", some 7), ("b", none), ("c", none), ("d", none)]

private def placedDefaults := setup ++
  "seed=[7,8]\ndef f(seed=list(([mark(2,seed) for seed in mark(1,seed)])),\n" ++
  "      flag=mark(3,True), *, data={n:mark(5,n+1) for n in mark(4,seed)}):\n" ++
  "  if flag:\n    seed[0]+=data[7]\n  return seed\n" ++
  "seed[0]=99\na=f()\nb=f()\nc=f(seed=[10],data={7:2})\n" ++
  "out=a[0]+b[1]+c[0] if seed[0]==99 else 0"

private def failedDefault := setup ++
  "bag=[1,2]\ndef rejected(first=[mark(1,41) for n in [0]],\n" ++
  "             bad={mark(2,n if n==1 else []):mark(3,n) for n in bag}, *, later=mark(9,0)):\n" ++
  "  return first\nout=mark(10,99)"

private def revisitedDefault := setup ++
  "def size(value=[[y for x in source if mark(x,x) or y for y in [2]] for source in [[1],[0]]],\n" ++
  "         *, later=mark(3,0)):\n  return len(value)\nout=size()"

/-- The pinned Go revisit observation records its reused comprehension locals. -/
public def comprehensionDefaultControls :
    List (String × String × String × String × String × List (String × Option Int)) := [
  ("comprehension-default-enclosing-scope-order-and-reuse", placedDefaults, "publication", "43",
    historyText [1,2,2,3,4,5,5], [("n", none)]),
  ("comprehension-default-failure-retains-effects", failedDefault, "runtime", "unhashable type: list",
    historyText [1,2,3,2,3], [("rejected", none), ("out", none)]),
  ("comprehension-default-go-reuses-locals-on-revisit", revisitedDefault, "publication", "2",
    historyText [1,0,3], [])]

#guard published placedDefaults 43 [1,2,2,3,4,5,5]
#guard (failureState failedDefault [1,2,3,2,3] (fun | .unhashableKey (.list _) => true | _ => false)).any
  fun state => reachedBindings failedDefault state [("rejected", none), ("out", none)]
#guard (failureState revisitedDefault [1,0] (fun | .uninitialized slot => slot == fileSlot "y" | _ => false)).any
  fun state => reachedBindings revisitedDefault state [("size", none), ("out", none)]

-- Omitted arguments receive the original default list. Both a positional
-- and a keyword-only comprehension result remain reachable through the closure.
#guard (Id.run do
  let .ok (.ok published state) := runUtf8 placedDefaults.toUTF8 | return false
  let some (.function address) := published.exports.lookup "f" | return false
  let .ok closure _ := Functions.getClosure address state | return false
  let [(seed, .list saved), (flag, .scalar (.bool true)), (data, .dict dictionary)] :=
    closure.defaults | return false
  let some (.list override) := published.exports.lookup "c" | return false
  return [seed, flag, data] == (["seed", "flag", "data"].map fileSlot) &&
    published.exports.lookup "a" == some (.list saved) && published.exports.lookup "b" == some (.list saved) &&
    override != saved && state.heap[saved]? == some ⟨.list [int 23, int 8], true⟩ &&
    (state.heap[dictionary]?.any Lists.Cell.frozen) : Bool)

-- Revisit the same lowered definition in a reached frame after changing its
-- input. The previous successful closure and enclosing iterator survive the error.
#guard (Id.run do
  let .ok parsed := parseUtf8 failedDefault.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let _ :: .exec (.defineWithDefaults name id defaults) :: earlierCommands :=
    resolved.source.commands.reverse | return false
  let host : Modules.Catalog := fun _ => none
  let .ok () entered := Modules.runCommands resolved.program host earlierCommands.reverse (Modules.enter resolved.source {}) |
    return false
  let bagSlot := globalSlot "bag"
  let .ok (.list bag) := entered.bindingValue bagSlot | return false
  let .ok goodBag ready := Lists.allocate [int 1] entered | return false
  let target := globalSlot name
  let run := Modules.runCommand resolved.program host (.exec (.defineWithDefaults name id defaults))
  let .ok () earlier := run (ready.write bagSlot goodBag) | return false
  let .ok (.function old) := earlier.bindingValue target | return false
  let before := { earlier.write bagSlot (.list bag) with iterators := [bag] }
  let .error (.runtime (.unhashableKey (.list _))) reached := run before | return false
  let added := reached.heap.toList.drop before.heap.size
  return (reached.bindingValue target).toOption == some (.function old) &&
    reached.slots target == before.slots target && reached.iterators == [bag] &&
    observesEvents reached [1,2,3,9,1,2,3,2,3] &&
    added.any (fun cell => cell.contents == .list [int 41]) &&
    added.all (fun cell => match cell.contents with
      | .function closure => closure.declaration != id
      | _ => true) &&
    defaults.all (fun (slot, _) =>
      let saved := Functions.Comprehensions.defaultSlot slot
      (reached.slots saved).isNone && (reached.bindings saved).isNone) : Bool)

private def patternCallLocations : Bool := Id.run do
  let .ok parsed := parseUtf8 "a,b=take([f(x) for x in g()])".toUTF8 | return false
  let [command] := parsed.commands | return false
  return command.application.isSome && command.nestedCalls.map (·.callee.start.byte) == [10,24]

#guard patternCallLocations

private def storeGeneratorLayout : Bool := Id.run do
  let source := "i=[(0,9)]\nxs=[0]\nout=[i for (i,xs[i]) in i]"
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok compiled := Modules.Resolve.resolve parsed.toCommands | return false
  let [_, _, .exec (.assignCompExpr "out" expression)] := compiled.source.commands | return false
  let .listComprehension [localSlot] (.name item) (.plain (.atom (.read (.bound outer)))) rest :=
    expression | return false
  let .bindPattern pattern (.yield (.plain (.atom (.read (.bound head))))) := rest | return false
  let .sequence [.name bound, .subscript (.atom (.read (.bound receiver)))
    (.atom (.read (.bound index)))] := pattern | return false
  return compiled.source.globals == ["i","xs","out"] && item == Functions.Comprehensions.generatorItem &&
    outer == globalSlot "i" && receiver == globalSlot "xs" &&
    [localSlot, bound, index, head].all (· == fileSlot "i")

#guard storeGeneratorLayout

/-- Syntax acceptance or a checked profile rejection, with the pinned Go parse decision. -/
public def comprehensionSyntax : List (String × String × Option DiagnosticKind × Bool) := [
  ("comprehension-missing-in", "out=[x for x [2]]", some (.unsupported .subscript), false),
  ("comprehension-bare-tuple-iterable", "out=[x for x in 1,2]", some (.expected "']', 'for' or 'if'"), false),
  ("comprehension-trailing-comma", "out={x:x for x in [2],}", some (.expected "'}', 'for' or 'if'"), false),
  ("comprehension-subscript-binder", "xs=[0]\nout=[i for (i,xs[i]) in [(0,9)]]", none, true),
  ("comprehension-parameter-default", "def f(x=[y for y in [1]]):\n  return x", none, true),
  ("comprehension-augmented-subscript-store", "d=[0]\nd[0]+=[x for x in [2]][0]", none, true)]

#guard comprehensionSyntax.all fun (_, source, expected, _) =>
  (frontendDiagnostic source).map Diagnostic.kind == expected

end Silmaril.Languages.Starlark.Frontend.Module
