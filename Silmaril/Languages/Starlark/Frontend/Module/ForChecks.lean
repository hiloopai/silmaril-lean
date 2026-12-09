module

import Silmaril.Languages.Starlark.Frontend.Module.Thms
public import Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Defs
import all Silmaril.Languages.Starlark.Frontend.Defs
import all Silmaril.Languages.Starlark.Frontend.Lexer.Defs
import all Silmaril.Languages.Starlark.Modules.Resolve.Defs
import all Silmaril.Languages.Starlark.Functions.Lowering.Resolve.Defs
import all Silmaril.Languages.Starlark.Functions.Denotation.Defs
meta import Lean.Elab.Tactic.Cbv
meta import Silmaril.Languages.Starlark.Frontend.Defs
meta import Silmaril.Languages.Starlark.Frontend.InlineSuite.Defs
meta import Silmaril.Languages.Starlark.Modules.Resolve.Defs
meta import Silmaril.Languages.Starlark.Modules.Defs
meta import Silmaril.Languages.Starlark.Functions.Denotation.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

private def listLoop :=
  "def f():\n  for x in [9, 2, 7]:\n    seen=[x]\n  return x\nout=f()"

private def tupleLoop :=
  "def f():\n  for x in (9, 2, 7):\n    seen=[x]\n  return x\nout=f()"

private def dictLoop :=
  "def f():\n  for key in {'z':1, 'aa':2}:\n    last=key\n  return len(last)\nout=f()"

private def rangeLoop :=
  "def f():\n  for x in range(2, 9, 3):\n    seen=[x]\n  return x\nout=f()"

private def emptyLoop :=
  "def f(x):\n  for x in []:\n    pass\n  return x\nout=f(99)"

private def emptyLocal :=
  "def f():\n  for x in []:\n    pass\n  return x\nout=f()"

private def shadowedIterable :=
  "x=[7]\ndef f():\n  for x in x:\n    pass\n  return x\nout=f()"

private def nestedLoop :=
  "def f():\n  for x in [4, 8]:\n    for y in (0, 5, 6):\n      if y:\n        break\n" ++
  "      continue\n      len(9)\n  return x\nout=f()"

private def breakLoop :=
  "def f():\n  for x in [9, 2, 7]:\n    break\n    len(9)\n  return x\nout=f()"

private def returningLoop :=
  "# 雪\r\ndef f():\r\n  for item in range(3):\r\n    return item\r\n  return len(9)\r\nout=f()\r\n"

private def failedBody :=
  "def f():\n  for x in [5, 7]:\n    seen=[x]\n    len(x)\n  return 99\nout=f()"

private def failedIterable :=
  "def f():\n  for x in len([70]):\n    pass\n  return 99\nout=f()"

private def nestedPattern :=
  "def f():\n  for [x, (x, [x, y,]),] in [[1, (2, range(7, 9))]]:\n" ++
  "    if y:\n      break\n  return x\nout=f()"

private def failedPattern (item : String) :=
  "def f():\n  for (a, [b, c], d) in [[1, [2, 3], 4], " ++ item ++
  ", [8, [9, 10], 11]]:\n    seen=[a]\n  tail=[99]\n  return d\nout=f()"

public def forControls : List Control := [
  ⟨"for-list-order", listLoop, .exportedInt 7⟩,
  ⟨"for-tuple-order", tupleLoop, .exportedInt 7⟩,
  ⟨"for-dictionary-key-order", dictLoop, .exportedInt 2⟩,
  ⟨"for-lazy-range-order", rangeLoop, .exportedInt 8⟩,
  ⟨"for-empty-preserves-parameter", emptyLoop, .exportedInt 99⟩,
  ⟨"for-empty-leaves-local-uninitialized", emptyLocal, .uninitializedLocal "x"⟩,
  ⟨"for-target-shadows-iterable-read", shadowedIterable, .uninitializedLocal "x"⟩,
  ⟨"for-continue-and-inner-break", nestedLoop, .exportedInt 8⟩,
  ⟨"for-break-skips-tail", breakLoop, .exportedInt 9⟩,
  ⟨"for-return-skips-iterations-and-suffix", returningLoop, .exportedInt 0⟩,
  ⟨"for-reached-suite-error", failedBody, .integerHasNoLength⟩,
  ⟨"for-reached-noniterable", failedIterable, .notIterable⟩,
  ⟨"for-reject-break-outside-loop", "def f():\n  if 0:\n    break\n  return 1", .loopControlOutside "break"⟩,
  ⟨"for-reject-continue-outside-loop", "def f():\n  continue\n  return 1", .loopControlOutside "continue"⟩,
  ⟨"for-bare-tuple", "def f():\n  for a, b in [(4, 7), [5, 8]]:\n    pass\n  return b\nout=f()", .exportedInt 8⟩,
  ⟨"for-grouped-name", "def f():\n  for (x) in [7]:\n    return x\nout=f()", .exportedInt 7⟩,
  ⟨"for-singleton-tuple", "def f():\n  for (x,) in [[7]]:\n    return x\nout=f()", .exportedInt 7⟩,
  ⟨"for-singleton-list", "def f():\n  for [x,] in [(7,)]:\n    return x\nout=f()", .exportedInt 7⟩,
  ⟨"for-empty-tuple-target", "def f():\n  for () in [[], ()]:\n    return 7\nout=f()", .exportedInt 7⟩,
  ⟨"for-empty-list-target", "def f():\n  for [] in [range(0)]:\n    return 7\nout=f()", .exportedInt 7⟩,
  ⟨"for-empty-target-arity", "def f():\n  for [] in [[7]]:\n    pass\n  return 0\nout=f()", .unpackArity 0 1⟩,
  ⟨"for-nested-repeated-names", nestedPattern, .exportedInt 7⟩,
  ⟨"for-unpack-dictionary-keys",
    "def f(**kw):\n  for [a,b] in [kw]:\n    return len(a)\nout=f(z=1, aa=2)", .exportedInt 1⟩,
  ⟨"for-pattern-shadows-iterable", "b=[[1,2]]\ndef f():\n  for a,b in b:\n    pass\n    return a\nout=f()",
    .uninitializedLocal "b"⟩,
  ⟨"for-outer-short-unpack", failedPattern "[5, [6, 7]]", .unpackArity 3 2⟩,
  ⟨"for-inner-short-unpack", failedPattern "[5, [6], 7]", .unpackArity 2 1⟩,
  ⟨"for-inner-long-unpack", failedPattern "[5, range(1000000000), 7]", .unpackArity 2 1000000000⟩,
  ⟨"for-inner-noniterable-unpack", failedPattern "[5, 6, 7]", .unpackInteger⟩]

#guard forControls.all fun control => decide (observe control.source = some control.expected)

private def headerSpans : Option (String × Span × Span) := do
  let .ok [definition, _] := parseFileUtf8 returningLoop.toUTF8 | none
  let .define fn := definition.command | none
  let first :: _ := fn.body | none
  let .forIn (.name span name) iterable _ := first.stmt | none
  return (name, span, iterable.span)

example : headerSpans = some
    ("item", ⟨⟨23, 3, 7⟩, ⟨27, 3, 11⟩⟩, ⟨⟨31, 3, 15⟩, ⟨39, 3, 23⟩⟩) := by decide +kernel

private def normalizedLoop : Bool :=
  match parseUtf8 returningLoop.toUTF8 with
  | .ok parsed =>
    match parsed.toCommands with
    | [.define "f" _ (.seq (.forInTarget (.scalar (.read "item"))
        (.call (.scalar (.read "range")) [.scalar (.int 3)] [] none none) (.ret (some (.scalar (.read "item")))))
        (.ret _)), .assign "out" _] => true
    | _ => false
  | .error _ => false

set_option maxRecDepth 6000 in
example : normalizedLoop = true := by cbv

private def int (n : Int) : Lists.Value := .scalar (.int n)

private def activeCaller : Lists.State :=
  { heap := #[⟨.list [int 63], false⟩], iterators := [0] }

-- Execute the resolved body directly, before any call or module restoration.
private def runBody (text : String) : Option (Lists.Outcome Lists.Iteration.Flow) := do
  let parsed ← (parseUtf8 text.toUTF8).toOption
  let resolved ← (Modules.Resolve.resolve parsed.toCommands).toOption
  let declaration ← resolved.program[0]?
  let initial := Functions.activate activeCaller declaration [] []
  return Functions.run resolved.program declaration.body initial

private def seen (state : Lists.State) : List Int :=
  state.heap.toList.filterMap fun cell => match cell.contents with
    | .list [.scalar (.int value)] => some value
    | _ => none

private def observesOrder (text : String) (value : Int) (order : List Int) : Bool :=
  match runBody text with
  | some (.ok (.returned result) final) =>
    result == int value && final.iterators == activeCaller.iterators && seen final == 63 :: order
  | _ => false

#guard observesOrder listLoop 7 [9, 2, 7] && observesOrder tupleLoop 7 [9, 2, 7] &&
  observesOrder rangeLoop 8 [2, 5, 8] && observesOrder returningLoop 0 [] &&
  observesOrder breakLoop 9 [] && observesOrder nestedLoop 8 []

#guard match runBody failedBody, runBody failedIterable with
  | some (.error (.builtinType .len (.scalar (.int 5))) body),
      some (.error .notIterable operand) =>
    body.iterators == activeCaller.iterators && operand.iterators == activeCaller.iterators &&
      seen body == [63, 5] && seen operand == [63, 70] &&
      body.heap[3]? == some ⟨.list [int 5, int 7], false⟩
  | _, _ => false

private def failedBindings (item : String) (error : Lists.Error) (a : Int) (singletonLists : List Int) : Bool :=
  match runBody (failedPattern item) with
  | some (.error actual final) =>
    actual == error && final.iterators == activeCaller.iterators &&
      (["a", "b", "c", "d"].map fun name => (final.bindingValue (Modules.fileSlot name)).toOption) ==
        [some (int a), some (int 2), some (int 3), some (int 4)] &&
      seen final == singletonLists
  | _ => false

#guard failedBindings "[5, [6, 7]]" (.unpackArity 3 2) 1 [63, 1] &&
  failedBindings "[5, [6], 7]" (.unpackArity 2 1) 5 [63, 6, 1] &&
  failedBindings "[5, range(1000000000), 7]" (.unpackArity 2 1000000000) 5 [63, 1] &&
  failedBindings "[5, 6, 7]" (.unpackTarget (int 6)) 5 [63, 1]

#guard match runBody "def f():\n  shared=[7]\n  for left,right in [(shared,shared)]:\n    return len(left)" with
  | some (.ok (.returned result) final) =>
    match final.bindingValue (Modules.fileSlot "shared") with
    | .ok (.list address) =>
      result == int 1 && final.iterators == activeCaller.iterators &&
        (final.bindingValue (Modules.fileSlot "left")).toOption == some (.list address) &&
        (final.bindingValue (Modules.fileSlot "right")).toOption == some (.list address)
    | _ => false
  | _ => false

-- The failed second bind keeps the reached function-slot write and indexed
-- update, skips the body and leaves the caller's enclosing iterator active.
#guard match runBody ("def f():\n  xs=[0]\n" ++
    "  for a,xs[0],[b,c] in [(1,7,[2,3]),(5,8,[6]),(9,10,[11,12])]:\n" ++
    "    seen=[a]\n  return 99") with
  | some (.error (.unpackArity 2 1) final) =>
    let value := final.bindingValue ∘ Modules.fileSlot
    final.iterators == activeCaller.iterators && (value "a").toOption == some (int 5) &&
      (value "b").toOption == some (int 2) && (value "c").toOption == some (int 3) &&
      (final.bindings Functions.Comprehensions.generatorItem).isNone &&
      (final.bindings Functions.Comprehensions.expressionSlot).isNone &&
      match value "xs", value "seen" with
      | .ok (.list xs), .ok (.list seen) =>
        final.heap[xs]? == some ⟨.list [int 8], false⟩ &&
          final.heap[seen]? == some ⟨.list [int 1], false⟩
      | _, _ => false
  | _ => false

public def topLevelMixedFor := "xs=[0]\nfor xs[0] in [1]:\n  pass"

/-- The last field records pinned Go parse acceptance. -/
public def forSyntaxControls : List (String × String × Option DiagnosticKind × Bool) := [
  ("for-bare-trailing-comma", "def f():\n  for a,b, in []:\n    pass", some (.expected "a loop target pattern"), false),
  ("for-pattern-double-comma", "def f():\n  for [a,,b] in []:\n    pass", some (.expected "a loop target pattern"), false),
  ("for-literal-leaf", "def f():\n  for [a,1] in []:\n    pass", some (.expected "a loop target pattern"), true),
  ("for-index-store", "def f(xs):\n  for [a,xs[0]] in []:\n    pass", none, true),
  ("for-field-store-outside-profile", "def f(xs):\n  for xs.field in []:\n    pass", some (.unsupported .attribute), true),
  ("for-inline-outside-profile", "def f():\n  for x in [1]: pass", none, true), -- Keep the oracle case ID.
  ("for-top-level-index-store-outside-profile", topLevelMixedFor,
    some (.unsupported .compoundStatement), true),
  ("for-top-level-outside-profile", "for x in [1]:\n  pass", some (.unsupported .compoundStatement), true)]

#guard forSyntaxControls.all fun (_, source, expected, _) =>
  (frontendDiagnostic source).map Diagnostic.kind == expected

end Silmaril.Languages.Starlark.Frontend.Module
