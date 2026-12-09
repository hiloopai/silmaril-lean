module

public import Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Functions.Denotation.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

private def swap :=
  "def f(a,b):\n  a,b = b,a\n  return b\nout=f(7,9)"

private def repeated :=
  "def pack(before):\n  return (0,[before,7])\ndef f(x):\n  [x, (saved,x,),] = pack(x)\n" ++
  "  return saved if x else 0\nout=f(41)"

private def nested :=
  "def f():\n  last=0\n  for row in [[4,[8,9]], [5,[6,7]]]:\n    if row:\n" ++
  "      [a, [a, last]] = row\n  return last if a else 0\nout=f()"

private def initialized := "def f():\n  a=11; b=12; c=13; d=14\n"
private def afterAssignment := "  after=[99]\n  return a\nout=f()"

private def assignThen (rhs : String) :=
  initialized ++ "  (a,[b,c],d) = " ++ rhs ++ "\n" ++ afterAssignment

private def nestedFailure := initialized ++
  "  for row in [[5,[6],7]]:\n    if row:\n      (a,[b,c],d) = row\n" ++ afterAssignment

private def goodRhs := "len([70]), [6,7], len([71])"
private def shortRhs := "len([70]), [6,7]"
private def innerShortRhs := "len([70]), [6], len([71])"
private def innerInvalidRhs := "len([70]), 6, len([71])"
private def failedRhs := "len([70]), len(6), len([71])"

/-- Shared controls for name-pattern assignments from UTF-8 module suites. -/
public def patternAssignmentControls : List Control := [
  ⟨"body-pattern-bare-swap", swap, .exportedInt 7⟩,
  ⟨"body-pattern-call-and-repeated-name", repeated, .exportedInt 41⟩,
  ⟨"body-pattern-in-nested-suites", nested, .exportedInt 7⟩,
  ⟨"body-pattern-bare-rhs-order", assignThen goodRhs, .exportedInt 1⟩,
  ⟨"body-pattern-group-singleton-and-empty",
    "def f():\n  (x) = 9\n  (y,) = [x]\n  [] = ()\n  () = []\n  return y\nout=f()", .exportedInt 9⟩,
  ⟨"body-pattern-ordered-dictionary-keys",
    "def f():\n  [a,b] = {'z':1,'aa':2}\n  return len(a)\nout=f()", .exportedInt 1⟩,
  ⟨"body-pattern-rhs-shadows-global", "saved=[1,2]\ndef f():\n  a,saved = saved\n  return a\nout=f()",
    .uninitializedLocal "saved"⟩,
  ⟨"body-pattern-unreached-leaf-shadows-global",
    "saved=99\ndef f():\n  if 0:\n    a,[saved] = (1,[2])\n  return saved\nout=f()", .uninitializedLocal "saved"⟩,
  ⟨"body-pattern-outer-short", assignThen shortRhs, .unpackArity 3 2⟩,
  ⟨"body-pattern-nested-short", assignThen innerShortRhs, .unpackArity 2 1⟩,
  ⟨"body-pattern-error-inside-loop", nestedFailure, .unpackArity 2 1⟩,
  ⟨"body-pattern-nested-noniterable", assignThen innerInvalidRhs, .unpackInteger⟩,
  ⟨"body-pattern-rhs-failure", assignThen failedRhs, .integerHasNoLength⟩]

#guard patternAssignmentControls.all fun control => decide (observe control.source = some control.expected)

private def int (value : Int) : Lists.Value := .scalar (.int value)

-- Observe the local frame before function and module restoration.
private def bodyResult (source : String) : Option (Lists.Outcome Lists.Iteration.Flow) := do
  let parsed ← (parseUtf8 source.toUTF8).toOption
  let resolved ← (Modules.Resolve.resolve parsed.toCommands).toOption
  let declaration ← resolved.program[0]?
  let caller : Lists.State := { heap := #[⟨.list [int 63], false⟩], iterators := [0] }
  return Functions.run resolved.program declaration.body (Functions.activate caller declaration [] [])

private def reached (source : String) (expected : Except Lists.Error Lists.Iteration.Flow)
    (bindings allocations : List Int) : Bool := Id.run do
  let some outcome := bodyResult source | return false
  let (result, state) := match outcome with
    | .ok flow next => ((.ok flow : Except Lists.Error Lists.Iteration.Flow), next)
    | .error error next => (.error error, next)
  let values := ["a", "b", "c", "d"].map fun name =>
    (state.bindingValue (Modules.fileSlot name)).toOption
  let singletons := state.heap.toList.filterMap fun cell => match cell.contents with
    | .list [.scalar (.int value)] => some value
    | _ => none
  let agrees := match result, expected with
    | .ok actual, .ok want => decide (actual = want)
    | .error actual, .error want => decide (actual = want)
    | _, _ => false
  return agrees && state.iterators == [0] &&
    values == bindings.map (some ∘ int) && singletons == allocations

#guard reached (assignThen goodRhs) (.ok (.returned (int 1))) [1, 6, 7, 1] [63, 70, 71, 99] &&
  reached (assignThen shortRhs) (.error (.unpackArity 3 2)) [11, 12, 13, 14] [63, 70] &&
  reached (assignThen innerShortRhs) (.error (.unpackArity 2 1)) [1, 12, 13, 14] [63, 70, 6, 71] &&
  reached (assignThen innerInvalidRhs) (.error (.unpackTarget (int 6))) [1, 12, 13, 14] [63, 70, 71] &&
  reached (assignThen failedRhs) (.error (.builtinType .len (int 6))) [11, 12, 13, 14] [63, 70] &&
  reached nestedFailure (.error (.unpackArity 2 1)) [5, 12, 13, 14] [63, 6]

private def normalizedSwap : Bool :=
  match parseUtf8 swap.toUTF8 with
  | .ok parsed =>
    match parsed.toCommands with
    | [.define "f" _ (.seq (.assignTarget (.tuple [.scalar (.read "a"), .scalar (.read "b")])
        (.tuple [.scalar (.read "b"), .scalar (.read "a")])) (.ret _)), .assign "out" _] => true
    | _ => false
  | .error _ => false

#guard normalizedSwap

/-- Parser acceptance for the pinned Go and checked UTF-8 target profiles. -/
public def patternAssignmentSyntax : List (String × String × Bool × Bool) := [
  ("body-pattern-bare-target-trailing-comma", "def f():\n  a,b, = (1,2)", false, false),
  ("body-pattern-bare-rhs-trailing-comma", "def f():\n  (a,b) = 1,2,", false, false),
  ("body-pattern-index-leaf", "def f(xs):\n  [a,xs[0]] = (1,2)", true, true),
  ("body-pattern-field-leaf-outside-profile", "def f(xs):\n  (a,xs.field) = (1,2)", true, false),
  ("body-pattern-literal-leaf", "def f():\n  (a,1) = (1,2)", true, false)]

#guard patternAssignmentSyntax.all fun (_, source, _, accepts) => (frontendDiagnostic source).isNone == accepts

end Silmaril.Languages.Starlark.Frontend.Module
