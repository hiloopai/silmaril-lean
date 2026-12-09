module

import Batteries.Data.Except
import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.NormalTry.Thms
import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.ExceptionalTry.Thms
meta import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ExceptionalTry.Defs
meta import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LocalModules.Defs
meta import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs
meta import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Defs
meta import Silmaril.Languages.Python.Core.Module.Functions.Defs
meta import Silmaril.Languages.Python.Core.Module.SeededCall.Defs
meta import Silmaril.Languages.Python.Core.Module.SeededCall.Observation.Defs
meta import Silmaril.Languages.Python.Core.Closure.Defs
meta import Silmaril.Languages.Python.Source.Scope.Defs

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded

open Core.Module.SeededCall (Namespace Result)

private def lengthSource (right : Source.Expr) : Source.Module :=
  ⟨[.assign "before" (.integer 7),
    .assert_ (.comparison (.callWith (.name "len")
      [(.positional, .list_ [.integer 4, .boolean false])]) [(.eq, right)]) none,
    .assign "after" (.integer 9)]⟩

private def lengthRun (space : Namespace) (right : Source.Expr)
    (completion : Except ModuleFailure Unit) (receipt : Result) : Bool :=
  match Run.compile (lengthSource right) with
  | .error _ => false
  | .ok compiled =>
    let heap : Core.Closure.Heap := ⟨1, fun address => if address = 0 then some (.int 23) else none, [], []⟩
    let result := run space compiled heap
    let before := space.bindGlobal "before" (.int 7)
    let expected := if completion.isOk then before.bindGlobal "after" (.int 9) else before
    result.completion == completion && result.residual.moduleGlobals == expected.moduleGlobals &&
      result.residual.builtins == space.builtins && result.heap.next == 1 &&
      (result.heap.contents 0).map seededValue == some (.int 23) &&
      (result.calls.map (fun call => (call.callee, call.observation.result))) == [("len", receipt)] &&
      result.calls.all (fun call => call.observation.caught.isNone)

private def stock : Namespace := legacyBoolCallableSeed .builtin

#guard lengthRun stock (.integer 2) (.ok ()) (.ok (.int 2))

#guard lengthRun (stock.bindGlobal "len" .none) (.name "missing_right")
  (.error (.raised (.runtime .notCallable))) (.error (.raised (.runtime .notCallable)))

#guard lengthRun stock (.name "missing_right")
  (.error (.raised (.runtime (.nameError "missing_right")))) (.ok (.int 2))

#guard lengthRun .empty (.name "missing_right")
  (.error (.raised (.runtime (.nameError "len")))) (.error (.raised (.runtime (.nameError "len"))))

private def tupleLengthCallEvidence (placement : SeedPlacement) (expected : Nat) : Bool := Id.run do
  let call := Source.Expr.call (.name "len") [.tuple [.integer 7, .boolean false]]
  let source : Source.Module := ⟨[.expression (.call (.name "___assertEqual") [call, .integer expected])]⟩
  let .ok compiled := Run.compile source | return false
  let space := legacyBoolCallableSeed placement
  let result := run space compiled
  let expectedResult := if expected == 2 then .ok ()
    else .error (.raised (.assertionError (.integerPair 2 expected)))
  return result.completion == expectedResult && result.heap.next == 0 &&
    result.calls.map (·.callee) == ["len", "___assertEqual"] &&
    (result.calls.head?).map (·.observation.result) == some (.ok (.int 2))

#guard tupleLengthCallEvidence .builtin 2
#guard tupleLengthCallEvidence .preamble 2
#guard tupleLengthCallEvidence .preamble 1

open Core.Closure in
#guard match Executor.invokeStockLen Heap.empty some [.tupleObject ⟨some 0, [.int 1]⟩] with
  | .error .unsupportedPreparedCall => true
  | _ => false

open Core.Closure in
#guard match Executor.invokeStockLen Heap.empty some [.text (Core.Text.ofString "a")] with
  | .error .unsupportedPreparedCall => true
  | _ => false

private def bytesEvidence (placement : SeedPlacement) : Bool := Id.run do
  let call := Source.Expr.call (.name "make")
  let source : Source.Module := ⟨[
    .try_ [.expression (call [.text [65]])]
      [⟨some (.name "TypeError"), none, [.assign "caught" (.integer 1)]⟩] [] [],
    .assign "encoded" (call [.text [0xe9, 0x1f40d], .text ("utf-8".toList.map Char.val)]),
    .assign "kind" (.call (.name "type") [.name "encoded"])]⟩
  let .ok compiled := Run.compile source | return false
  let extra : Core.Module.SeededCall.Bindings :=
    [("make", .builtin .bytes), ("TypeError", .exceptionClass .typeError), ("type", .stockTypeClass)]
  let space : Namespace := match placement with
    | .builtin => ⟨[], extra⟩
    | .preamble => ⟨extra, []⟩
  let reached := run space compiled
  return reached.completion == .ok () && reached.heap.next == 0 &&
    reached.residual.lookupGlobal "caught" == some (.int 1) &&
    reached.residual.lookupGlobal "encoded" == some (.bytes [195, 169, 240, 159, 144, 141]) &&
    reached.residual.lookupGlobal "kind" == some (.builtin .bytes)

#guard bytesEvidence .builtin
#guard bytesEvidence .preamble

open Core.Closure in
#guard match Executor.invokeStockBytes Heap.empty some
    [.text (Core.Text.ofString "A"), .text (Core.Text.ofString "latin-1")] with
  | .error .unsupportedPreparedCall => true
  | _ => false

open Core.Closure in
#guard match Core.Text.ofPoints? [0xd800] with
  | some text =>
    match Executor.invokeStockBytes Heap.empty some [.text text, .text (Core.Text.ofString "utf-8")] with
    | .error .unsupportedPreparedCall => true
    | _ => false
  | none => false

private def evalSyntaxEvidence (placement : SeedPlacement) : Bool := Id.run do
  let diagnostic := Core.Closure.ExceptionInstance.invalidEvalSyntax (Core.Text.ofString "41 ; 73 ") 4
  let source : Source.Module := ⟨[
    .try_ [.expression (.call (.name "evaluate") [.text ((" 41 ; 73 ").toList.map Char.val)]),
        .assert_ (.boolean false) none]
      [⟨some (.name "SyntaxError"), some "caught", [.assign "saved" (.name "caught")]⟩] [] []]⟩
  let .ok compiled := Run.compile source | return false
  let extra : Core.Module.SeededCall.Bindings :=
    [("evaluate", .builtin .eval), ("SyntaxError", .exceptionClass .syntaxError)]
  let space : Namespace := match placement with
    | .builtin => ⟨[], extra⟩
    | .preamble => ⟨extra, []⟩
  let reached := run space compiled
  return reached.completion == .ok () && reached.heap.next == 0 &&
    reached.residual.lookupGlobal "saved" == some (.exceptionInstance diagnostic) &&
    (reached.residual.lookupGlobal "caught").isNone &&
    reached.calls.map (·.observation.result) ==
      [.error (.raised (.runtime (.raisedInstance diagnostic)))]

#guard evalSyntaxEvidence .builtin
#guard evalSyntaxEvidence .preamble

open Core.Closure in
#guard match invokeStockEval some [.text (Core.Text.ofString "1 + 2")] with
  | .error .unsupportedPreparedCall => true
  | _ => false

open Core.Closure in
#guard match invokeStockEval some [.text (Core.Text.ofString "1;02")] with
  | .error .unsupportedPreparedCall => true
  | _ => false

private def closureTupleEvidence (placement : SeedPlacement) : Bool := Id.run do
  let call name := Source.Expr.call (.name name) []
  let check name expected := Source.Stmt.expression (.call (.name "___assertEqual")
    [call name, .integer expected])
  let source : Source.Module := ⟨[
    .functionDef "maker" [] [
      .assign "number" (.integer 1),
      .functionDef "globalRead" [] [
        .globalDecl ["number"], .return_ (some (.name "number"))] [] none,
      .functionDef "capturedRead" [] [.return_ (some (.name "number"))] [] none,
      .return_ (some (.tuple [.name "globalRead", .name "capturedRead"]))] [] none,
    .assign "number" (.integer 9),
    .assignTargets [.tuple [.name "g", .name "h"]] (call "maker"),
    .assign "alias" (.name "h"),
    .assign "h" (.integer 0),
    check "g" 9,
    check "alias" 1]⟩
  let .ok compiled := Run.compile source | return false
  let reached := run (legacySeed placement) compiled
  let some (.function g) := reached.residual.lookupGlobal "g" | return false
  let some (.function saved) := reached.residual.lookupGlobal "alias" | return false
  return reached.completion == .ok () && reached.heap.next == 2 &&
    g.captures.toList.isEmpty && g.closureTuple.isNone &&
    saved.captures.toList.map (·.address) == [0] && saved.closureTuple == some ⟨1⟩ &&
    reached.heap.closureCells? ⟨1⟩ == some [⟨0⟩] &&
    reached.calls.map (·.observation.result) ==
      [.ok (.functionTuple g [saved]), .ok (.int 9), .ok .none, .ok (.int 1), .ok .none]

#guard closureTupleEvidence .builtin
#guard closureTupleEvidence .preamble

private def booleanFloatEvidence (placement : SeedPlacement) : Bool := Id.run do
  let source : Source.Module := ⟨[false, true].flatMap fun value =>
    let converted := Source.Expr.call (.name "float") [.boolean value]
    [.expression (.call (.name "___assertEqual")
      [converted, .floatDecimal value.toNat 0]),
     .expression (.call (.name "___assertIsNot") [converted, .boolean value])]⟩
  let .ok compiled := Run.compile source | return false
  let legacy := legacySeed placement
  let extra : Core.Module.SeededCall.Bindings :=
    [("float", .builtin .float), ("___assertIsNot", .helper .assertIsNot)]
  let space := match placement with
    | .builtin => { legacy with builtins := extra ++ legacy.builtins }
    | .preamble => { legacy with moduleGlobals := extra ++ legacy.moduleGlobals }
  let reached := run space compiled
  let expected := [false, true].flatMap fun value =>
    let converted : Result := .ok (.float64 (Core.Closure.floatOfBool value))
    [("float", converted), ("___assertEqual", .ok .none),
     ("float", converted), ("___assertIsNot", .ok .none)]
  return reached.completion == .ok () && reached.heap.next == 0 &&
    (reached.calls.map fun call => (call.callee, call.observation.result)) == expected

#guard booleanFloatEvidence .builtin
#guard booleanFloatEvidence .preamble

open Core.Closure in
#guard match invokeStockFloat some [.int 1] with
  | .error .unsupportedPreparedCall => true
  | _ => false

private def listIteratorEvidence (placement : SeedPlacement) (grow : Bool) : Bool := Id.run do
  let nextValue := Source.Expr.call (.attribute (.name "cursor") "__next__") []
  let setup : List Source.Stmt := if grow then [
    .assign "items" (.list_ [.integer 5]),
    .assign "cursor" (.call (.name "iter") [.name "items"]),
    .expression (.call (.attribute (.name "items") "append") [.integer 6])]
    else [.assign "cursor" (.call (.name "iter") [.list_ [.integer 5, .integer 6]])]
  let source : Source.Module := ⟨setup ++ [
    .assert_ (.comparison nextValue [(.eq, .integer 5)]) none,
    .assert_ (.comparison nextValue [(.eq, .integer 6)]) none,
    .try_ [.assert_ (.booleanOp .and_ [nextValue, .boolean false]) none]
      [⟨some (.name "StopIteration"), none, [.assign "caught" (.integer 5)]⟩] [] [],
    .assert_ (.comparison (.name "caught") [(.eq, .integer 5)]) none]⟩
  let .ok compiled := Run.compile source | return false
  let legacy := legacySeed placement
  let bindings : Core.Module.SeededCall.Bindings :=
    [("iter", .builtin (.iterator .iter)), ("StopIteration", .exceptionClass .stopIteration)]
  let space := match placement with
    | .builtin => { legacy with builtins := bindings ++ legacy.builtins }
    | .preamble => { legacy with moduleGlobals := bindings ++ legacy.moduleGlobals }
  let reached := run space compiled
  let some (some (.listIteratorData .exhausted)) := reached.heap.lookup ⟨1⟩ | return false
  return reached.completion == .ok () && reached.heap.next == 2 &&
    reached.residual.lookupGlobal "cursor" == some (.listIterator ⟨1⟩) &&
    reached.residual.lookupGlobal "caught" == some (.int 5) &&
    reached.calls.map (·.observation.result) ==
      [.ok (.listIterator ⟨1⟩), .ok (.int 5), .ok (.int 6),
       .error (.raised (.runtime (.raisedInstance (.empty .stopIteration))))]

#guard listIteratorEvidence .builtin false
#guard listIteratorEvidence .preamble false
#guard listIteratorEvidence .builtin true

private def moduleTextEvidence (placement : SeedPlacement) : Bool := Id.run do
  let source : Source.Module := ⟨[
    .assign "text" (.text [233, 128512, 55296]),
    .assign "saved" (.name "text"),
    .assign "text" (.text [122]),
    .expression (.call (.name "___assertEqual") [.name "saved", .text [233, 128512, 55296]]),
    .assign "saved" (.name "missing")]⟩
  let .ok compiled := Run.compile source | return false
  let space := legacySeed placement
  let result := run space compiled
  return result.completion == .error (.raised (.runtime (.nameError "missing"))) &&
    result.residual.moduleGlobals ==
      [("text", .text ⟨[122], by decide⟩), ("saved", .text ⟨[233, 128512, 55296], by decide⟩)] ++ space.moduleGlobals &&
    result.residual.builtins == space.builtins &&
    result.heap.next == 0 && result.lists.objects.isEmpty &&
    result.calls.map (fun call => (call.callee, call.observation.result, call.observation.caught)) ==
      [("___assertEqual", .ok .none, none)]

#guard moduleTextEvidence .builtin
#guard moduleTextEvidence .preamble

private def textSliceEvidence (placement : SeedPlacement) (zero : Bool) : Bool := Id.run do
  let points := [65, 233, 128512, 769, 55296]
  let step := if zero then Source.Expr.integer 0 else .unary .negative (.integer 2)
  let left := Source.Expr.slice (.name "a") (some (.integer 100)) none (some step)
  let right := if zero then Source.Expr.name "missing" else .text [55296, 128512, 65]
  let guard := Source.Expr.unary .not_ (.comparison left [(.eq, right)])
  let raiseArm := Source.Stmt.raise_ (some (.call (.name "Exception") [.text []])) none
  let source : Source.Module := ⟨[.assign "a" (.text points), .if_ guard [raiseArm] [], .assign "tail" (.name "a")]⟩
  let .ok compiled := Run.compile source | return false
  let space := legacySeed placement
  let lists : Core.Module.ListHeap := ⟨#[[.int 31]]⟩
  let result := run space compiled (lists := lists)
  let text := Core.Text.mk [65, 233, 128512, 769, 55296] (by decide)
  let bound := space.bindGlobal "a" (.text text)
  let reached := if zero then bound else bound.bindGlobal "tail" (.text text)
  let completion := if zero then .error (.raised (.runtime .zeroSliceStep)) else .ok ()
  return result.completion == completion && result.residual.moduleGlobals == reached.moduleGlobals &&
    result.residual.builtins == space.builtins && result.heap.next == 0 && result.lists == lists &&
    result.calls.isEmpty

#guard textSliceEvidence .builtin false
#guard textSliceEvidence .preamble true
#guard (Core.Module.SeededCall.Raised.runtime .zeroSliceStep).classify == .valueError

private def textSliceOperandEvidence (placement : SeedPlacement) (zero : Bool) : Bool := Id.run do
  let points := [65, 233, 128512, 769, 55296]
  let step := if zero then Source.Expr.integer 0 else .unary .negative (.integer 2)
  let first := Source.Expr.slice (.text points) none none (some step)
  let second := if zero then Source.Expr.name "missing" else .text [55296, 128512, 65]
  let call := Source.Stmt.expression (.call (.name "___assertEqual") [first, second])
  let source : Source.Module := ⟨[call]⟩
  let .ok compiled := Run.compile source | return false
  let space := legacySeed placement
  let result := run space compiled
  let completion := if zero then .error (.raised (.runtime .zeroSliceStep)) else .ok ()
  let receipts := if zero then [] else [("___assertEqual", .ok .none, none)]
  return result.completion == completion && result.residual.moduleGlobals == space.moduleGlobals &&
    result.residual.builtins == space.builtins && result.heap.next == 0 && result.lists.objects.isEmpty &&
    result.calls.map (fun call => (call.callee, call.observation.result, call.observation.caught)) == receipts

#guard textSliceOperandEvidence .builtin false
#guard textSliceOperandEvidence .preamble true

private def normalTryEvidence : Bool := Id.run do
  let source : Source.Module := ⟨[.assign "flag" (.boolean false),
    .try_ [.assign "flag" (.boolean true), .pass]
      [⟨none, none, [.assign "unreachedHandler" (.integer 9)]⟩]
      [.assign "phase" (.integer 2)]
      [.assign "copied" (.name "phase"), .assign "stopped" (.name "missing")],
    .assign "unreachedTail" (.integer 11)]⟩
  let .ok compiled := Run.compile source | return false
  let heap : Core.Closure.Heap := ⟨1, fun x => if x = 0 then some (.int 23) else none, [], []⟩
  let lists : Core.Module.ListHeap := ⟨#[[.int 31]]⟩
  let result := run .empty compiled heap (lists := lists)
  let start := { Run.seed .empty heap with lists }
  let (events, state) := Run.runPrefix compiled.table 1000 (.ready start compiled.instructions)
  let .finished residual completion := state | return false
  return result.completion == .error (.raised (.runtime (.nameError "missing"))) &&
    result.residual.moduleGlobals == [("copied", .int 2), ("phase", .int 2), ("flag", .bool true)] &&
    result.residual.builtins.isEmpty && result.calls.isEmpty &&
    result.lists == lists && result.heap.next == heap.next && (result.heap.contents 0).map seededValue == some (.int 23) &&
    events.isEmpty && completion == .raised (.nameError "missing") && residual.lists == lists &&
    residual.heap.next == heap.next && (residual.heap.contents 0).map seededValue == some (.int 23) &&
    (residual.globals "flag").map seededValue == some (.bool true) &&
    (residual.globals "copied").map seededValue == some (.int 2) &&
    (residual.globals "unreachedHandler").isNone && (residual.globals "unreachedTail").isNone

#guard normalTryEvidence

private def exceptionalCleanupEvidence : Bool := Id.run do
  let statement := Source.Stmt.try_
    [.assign "body" (.integer 7), .assign "afterFailure" (.name "bodyMissing")]
    [] [] [.assign "copied" (.name "body")]
  let .ok compiled := Run.compile ⟨[statement, .assign "tail" (.integer 9)]⟩ | return false
  let heap : Core.Closure.Heap := ⟨1, fun slot => if slot = 0 then some (.int 23) else none, [], []⟩
  let lists : Core.Module.ListHeap := ⟨#[[.int 31]]⟩
  let (events, state) := Run.runPrefix compiled.table 10
    (.ready { Run.seed .empty heap with lists } compiled.instructions)
  let .finished ordinary completion := state | return false
  let seeded := run .empty compiled heap (lists := lists)
  return events.isEmpty && completion == .raised (.nameError "bodyMissing") &&
    (ordinary.globals "copied").map seededValue == some (.int 7) &&
    (ordinary.globals "afterFailure").isNone && (ordinary.globals "tail").isNone &&
    ordinary.lists == lists && ordinary.heap.next == heap.next &&
    (ordinary.heap.contents 0).map seededValue == some (.int 23) &&
    seeded.completion == .error (.raised (.runtime (.nameError "bodyMissing"))) &&
    seeded.residual.moduleGlobals == [("copied", .int 7), ("body", .int 7)] &&
    seeded.residual.builtins.isEmpty && seeded.calls.isEmpty && seeded.lists == lists &&
    seeded.heap.next == heap.next && (seeded.heap.contents 0).map seededValue == some (.int 23)

#guard exceptionalCleanupEvidence

private def exceptionalProfileFailureEvidence : Bool := Id.run do
  let .ok tree := Source.analyze ⟨[.pass]⟩ | return false
  let outsideProfile := ModuleEntry.Action.assertion (scope := tree.scope) (.binary .add (.integer 1) .none_)
  let failIfReached := ModuleEntry.Action.assertion (scope := tree.scope) .none_
  let plan : Functions.ExceptionalTry.Plan (Functions.ExceptionalTry.Step tree.scope) :=
    ⟨[.scalar outsideProfile], [.bare [.scalar failIfReached]], [], [.scalar failIfReached]⟩
  let ordinary := Run.runPrefix (fun _ => none) 2
    (.ready (Run.seed .empty) [.exceptionalTry plan, .scalar failIfReached])
  let .finished _ .scalarProfile := ordinary.2 | return false
  let seeded := runInstructions .empty [.exceptionalTry plan, .scalar failIfReached]
  return ordinary.1.isEmpty && seeded.completion == .error .unsupported && seeded.calls.isEmpty &&
    seeded.residual.moduleGlobals.isEmpty

#guard exceptionalProfileFailureEvidence

private def stockRaiseEvidence : Bool := Id.run do
  let points := [233, 128512, 55296]
  let message : Core.Text := ⟨points, by decide⟩
  let statement := Source.Stmt.try_
    [.assign "kept" (.integer 7),
     .raise_ (some (.callWith (.name "saved") [(.positional, .text points)])) none]
    [] [] [.assign "cleanup" (.name "kept")]
  let source : Source.Module := ⟨[
    .assign "saved" (.name "Exception"), .assign "Exception" .none_, statement, .assign "tail" (.integer 9)]⟩
  let .ok compiled := Run.compile source | return false
  let initial := (Run.seed .empty).bindGlobal "Exception" .stockException
  let (events, state) := Run.runPrefix compiled.table 10 (.ready initial compiled.instructions)
  let .finished ordinary completion := state | return false
  let space : Namespace := ⟨[], [("Exception", .exceptionClass .exception)]⟩
  let seeded := run space compiled
  return completion == .raised (.explicitException message) && events.isEmpty &&
    (ordinary.globals "saved").map seededValue == some (.exceptionClass .exception) &&
    (ordinary.globals "Exception").map seededValue == some .none &&
    (ordinary.globals "cleanup").map seededValue == some (.int 7) &&
    (ordinary.globals "tail").isNone &&
    seeded.completion == .error (.raised (.runtime (.explicitException message))) &&
    seeded.residual.builtins == space.builtins && seeded.calls.isEmpty &&
    seeded.residual.moduleGlobals == [("cleanup", .int 7), ("kept", .int 7),
      ("Exception", .none), ("saved", .exceptionClass .exception)]

#guard stockRaiseEvidence

private def typedHandlerEvidence : Bool := Id.run do
  let equal name number := Source.Stmt.assert_ (.comparison (.name name) [(.eq, .integer number)]) none
  let statement := Source.Stmt.try_ [.raise_ none none, .assert_ (.boolean false) none]
    [⟨some (.name "RuntimeError"), none, [.assign "x" (.integer 6)]⟩]
    [] [.assign "y" (.integer 7), equal "x" 6]
  let source : Source.Module := ⟨[statement, equal "y" 7]⟩
  let .ok compiled := Run.compile source | return false
  let seed := Run.seed .empty
  let (events, missingState) := Run.runPrefix compiled.table 10 (.ready seed compiled.instructions)
  let .finished missing (.raised (.nameError "x")) := missingState | return false
  let available := seed.bindGlobal "RuntimeError" (.exceptionClass .runtimeError)
  let (_, stockState) := Run.runPrefix compiled.table 10 (.ready available compiled.instructions)
  let .finished caught .normal := stockState | return false
  let space : Namespace := ⟨[], [("RuntimeError", .exceptionClass .runtimeError)]⟩
  let seeded := run space compiled
  let unseeded := run .empty compiled
  return events.isEmpty && (missing.globals "y").map seededValue == some (.int 7) &&
    (caught.globals "x").map seededValue == some (.int 6) &&
    unseeded.completion == .error (.raised (.runtime (.nameError "x"))) &&
    unseeded.residual.moduleGlobals == [("y", .int 7)] && unseeded.calls.isEmpty &&
    seeded.completion.isOk && seeded.residual.moduleGlobals == [("y", .int 7), ("x", .int 6)] &&
    seeded.residual.builtins == space.builtins && seeded.calls.isEmpty

#guard typedHandlerEvidence

private def namedRaiseEvidence (explicit : Bool) : Bool := Id.run do
  let operand := if explicit then Source.Expr.callWith (.name "saved") [] else .name "saved"
  let statement := Source.Stmt.try_ [.assign "before" (.integer 7), .raise_ (some operand) none]
    [] [] [.assign "after" (.name "before")]
  let source : Source.Module := ⟨[
    .assign "saved" (.name "TypeError"), .assign "TypeError" .none_, statement]⟩
  let .ok compiled := Run.compile source | return false
  let initial := (Run.seed .empty).bindGlobal "TypeError" (.exceptionClass .typeError)
  let (events, state) := Run.runPrefix compiled.table 10 (.ready initial compiled.instructions)
  let .finished ordinary completion := state | return false
  let space : Namespace := ⟨[], [("TypeError", .exceptionClass .typeError)]⟩
  let seeded := run space compiled
  let raised : Core.Closure.RuntimeError := .raisedInstance (.empty .typeError)
  return completion == .raised raised && events.isEmpty &&
    (ordinary.globals "saved").map seededValue == some (.exceptionClass .typeError) &&
    (ordinary.globals "after").map seededValue == some (.int 7) &&
    seeded.completion == .error (.raised (.runtime raised)) &&
    seeded.residual.moduleGlobals == [("after", .int 7), ("before", .int 7), ("TypeError", .none),
      ("saved", .exceptionClass .typeError)] && seeded.residual.builtins == space.builtins &&
    seeded.calls.isEmpty

#guard namedRaiseEvidence false
#guard namedRaiseEvidence true

private def handlerTargetEvidence (abrupt : Bool) : Bool := Id.run do
  let handler := [.assign "saved" (.name "caught")] ++
    if abrupt then [.assign "stopped" (.name "missing")] else [.assign "caught" (.integer 9)]
  let source : Source.Module := ⟨[
    .assign "caught" (.integer 5),
    .try_ [.raise_ (some (.name "TypeError")) none]
      [⟨some (.name "TypeError"), some "caught", handler⟩] []
      [.assign "cleaned" (.name "saved")]]⟩
  let .ok compiled := Run.compile source | return false
  let space : Namespace := ⟨[], [("TypeError", .exceptionClass .typeError)]⟩
  let instanceValue : Core.Module.SeededCall.Value := .exceptionInstance (.empty .typeError)
  let initial := (Run.seed .empty).bindGlobal "TypeError" (.exceptionClass .typeError)
  let (events, state) := Run.runPrefix compiled.table 10 (.ready initial compiled.instructions)
  let .finished ordinary completion := state | return false
  let seeded := run space compiled
  return events.isEmpty && completion == (if abrupt then .raised (.nameError "missing") else .normal) &&
    (ordinary.globals "caught").isNone && (ordinary.globals "cleaned").map seededValue == some instanceValue &&
    seeded.completion == (if abrupt then .error (.raised (.runtime (.nameError "missing"))) else .ok ()) &&
    seeded.residual.moduleGlobals == [("cleaned", instanceValue), ("saved", instanceValue)] &&
    seeded.residual.builtins == space.builtins && seeded.calls.isEmpty

#guard handlerTargetEvidence false
#guard handlerTargetEvidence true

private def moduleRaiseEvidence : Bool := Id.run do
  let source : Source.Module := ⟨[
    .assign "s" (.integer 1),
    .raise_ (some (.name "TypeError")) none,
    .assign "late" (.integer 2)]⟩
  let .ok compiled := Run.compile source | return false
  let error : Core.Closure.RuntimeError := .raisedInstance (.empty .typeError)
  let ordinarySeed := (Run.seed .empty).bindGlobal "TypeError" (.exceptionClass .typeError)
  let (events, state) := Run.runPrefix compiled.table 10 (.ready ordinarySeed compiled.instructions)
  let .finished ordinary completion := state | return false
  let space : Namespace := ⟨[], [("TypeError", .exceptionClass .typeError)]⟩
  let seeded := run space compiled
  let missing := run .empty compiled
  return events.isEmpty && completion == .raised error &&
    (ordinary.globals "s").map seededValue == some (.int 1) && (ordinary.globals "late").isNone &&
    seeded.completion == .error (.raised (.runtime error)) &&
    seeded.residual.moduleGlobals == [("s", .int 1)] && seeded.residual.builtins == space.builtins &&
    seeded.calls.isEmpty && missing.residual.moduleGlobals == [("s", .int 1)] &&
    missing.completion == .error (.raised (.runtime (.nameError "TypeError"))) && missing.calls.isEmpty

#guard moduleRaiseEvidence

private def discardedPositionalCallEvidence : Bool := Id.run do
  let fn name parameters body := Source.Stmt.functionDef name
    (parameters.map fun name => { name := name }) body [] none
  let call name arguments := Source.Stmt.expression (.call (.name name) arguments)
  let source : Source.Module := ⟨[
    fn "check" ["arg"] [.assert_ (.comparison (.name "arg") [(.eq, .integer 4)]) none],
    fn "outer" [] [call "check" [.integer 4]],
    call "outer" []]⟩
  let .ok compiled := Run.compile source | return false
  let .finished _ .normal := (Run.runPrefix compiled.table 64 compiled.start).2 | return false
  let seeded := run .empty compiled
  return seeded.completion.isOk &&
    seeded.calls.map (fun call => (call.callee, call.observation.result)) == [("outer", .ok .none)]

#guard discardedPositionalCallEvidence

private def stockObjectEvidence : Bool := Id.run do
  let construct name := Source.Stmt.assign name (.call (.name "object") [])
  let source : Source.Module := ⟨[
    construct "a", .assign "alias" (.name "a"), construct "b",
    .functionDef "readClass" [] [.return_ (some (.attribute (.name "alias") "__class__"))] [] none,
    .expression (.call (.name "readClass") [])]⟩
  let .ok compiled := Run.compile source | return false
  let space := stockObjectSeed .empty
  let reached := run space compiled
  return reached.completion.isOk && reached.heap.next == 2 &&
    reached.heap.hasStockObject ⟨0⟩ && reached.heap.hasStockObject ⟨1⟩ &&
    reached.residual.lookupGlobal "a" == some (.stockObject ⟨0⟩) &&
    reached.residual.lookupGlobal "alias" == some (.stockObject ⟨0⟩) &&
    reached.residual.lookupGlobal "b" == some (.stockObject ⟨1⟩) &&
    reached.calls.map (fun call => (call.callee, call.observation.result)) ==
      [("object", .ok (.stockObject ⟨0⟩)), ("object", .ok (.stockObject ⟨1⟩)), ("readClass", .ok .stockObjectClass)]

#guard stockObjectEvidence

private def linkedEqualityEvidence (placement : SeedPlacement) : Bool := Id.run do
  let source : Source.Module := ⟨[
    .functionDef "compare" [] [
      .assign "a" (.call (.name "object") []),
      .expression (.call (.name "___assertEqual") [.attribute (.name "a") "__class__", .name "object"])] [] none,
    .expression (.call (.name "compare") [])]⟩
  let .ok compiled := Run.compile source | return false
  let space := stockObjectSeed (legacySeed placement)
  let reached := run space compiled
  return reached.completion.isOk && reached.heap.next == 1 && reached.heap.hasStockObject ⟨0⟩ &&
    reached.residual.builtins == space.builtins &&
    reached.calls.map (fun call => (call.callee, call.observation.result)) == [("compare", .ok .none)]

#guard linkedEqualityEvidence .builtin
#guard linkedEqualityEvidence .preamble

private def linkedTypeEvidence (placement : SeedPlacement) : Bool := Id.run do
  let source : Source.Module := ⟨[
    .assign "query" (.name "type"),
    .assign "type" (.integer 0),
    .functionDef "compare" [] [
      .assign "a" (.call (.name "object") []),
      .expression (.call (.name "___assertEqual") [.call (.name "query") [.name "a"], .name "object"])] [] none,
    .expression (.call (.name "compare") [])]⟩
  let .ok compiled := Run.compile source | return false
  let space := stockTypeSeed (stockObjectSeed (legacySeed placement))
  let reached := run space compiled
  return reached.completion.isOk && reached.heap.next == 1 && reached.heap.hasStockObject ⟨0⟩ &&
    reached.residual.lookupGlobal "query" == some .stockTypeClass &&
    reached.residual.lookupGlobal "type" == some (.int 0) &&
    reached.residual.builtins == space.builtins &&
    reached.calls.map (fun call => (call.callee, call.observation.result)) == [("compare", .ok .none)]

#guard linkedTypeEvidence .builtin
#guard linkedTypeEvidence .preamble

private def iteratorContextEvidence : Bool := Id.run do
  let next := Source.Expr.call (.attribute (.name "it") "__next__") []
  let context := Source.Expr.attribute (.name "caught") "__context__"
  let source : Source.Module := ⟨[
    .assign "it" (.call (.name "iter") [.tuple [.integer 5]]),
    .try_ [
      .assert_ (.comparison next [(.eq, .integer 5)]) none,
      .assert_ (.booleanOp .and_ [next, .boolean false]) none]
      [⟨some (.name "StopIteration"), some "caught", [
        .assign "saved" (.name "caught"),
        .assert_ (.comparison context [(.is_, .none_)]) none,
        .raise_ none none]⟩] [] [.assign "cleaned" (.integer 1)]]⟩
  let .ok compiled := Run.compile source | return false
  let space : Namespace := ⟨[], [("iter", .builtin (.iterator .iter)),
    ("StopIteration", .exceptionClass .stopIteration)]⟩
  let reached := run space compiled
  let exceptionValue : Core.Closure.ExceptionInstance := .unchainedStopIteration ⟨1⟩
  return reached.completion == .error (.raised (.runtime (.raisedInstance exceptionValue))) &&
    reached.heap.next == 2 && (reached.heap.contents 0).map seededValue == some (.tupleIteratorData []) &&
    reached.residual.lookupGlobal "saved" == some (.exceptionInstance exceptionValue) &&
    reached.residual.lookupGlobal "caught" == none &&
    reached.residual.lookupGlobal "cleaned" == some (.int 1)

#guard iteratorContextEvidence

private def dictionaryCallbackEvidence (wrongArity : Bool) : Bool := Id.run do
  let operands := [.name "TypeError", .attribute (.name "d") "clear"] ++
    (if wrongArity then [.none_] else [])
  let source : Source.Module := ⟨[
    .assign "d" (.dictionary [(some (.integer 1), .integer 2)]),
    .expression (.call (.name "require") operands)]⟩
  let .ok compiled := Run.compile source | return false
  let space : Namespace := ⟨[], [("TypeError", .exceptionClass .typeError),
    ("require", .helper (.assertRaises (.text "did not raise exception")))]⟩
  let reached := run space compiled
  let entries := [(.scalar (.int 1), .scalar (.int 2))]
  let arity := Core.Closure.Class.typeError "dict.clear() takes no arguments (1 given)"
  if wrongArity then
    return reached.completion.isOk && reached.heap.dictionaryEntries? ⟨0⟩ == some entries &&
      reached.calls.map (fun call => (call.observation.result, call.observation.caught)) ==
        [(.ok .none, some (.runtime arity))]
  else
    return reached.completion == .error (.raised (.assertionError (.text "did not raise exception"))) &&
      reached.heap.dictionaryEntries? ⟨0⟩ == some []

#guard dictionaryCallbackEvidence true
#guard dictionaryCallbackEvidence false


private def execGlobalsEvidence (placement : SeedPlacement) : Bool := Id.run do
  let text (value : String) := Source.Expr.text (value.toList.map Char.val)
  let call (suite : String) := Source.Expr.call (.name "execute") [text suite, .name "g"]
  let source : Source.Module := ⟨[
    .assign "g" (.dictionary [(some (text "__builtins__"), .none_)]),
    .assign "alias" (.name "g"),
    .assign "result" (call "x = 1\npass\ny = x"),
    .try_ [.expression (call "x = 2\nz = missing\nx = 3")]
      [⟨some (.name "TypeError"), some "error", [.assign "caught" (.integer 1)]⟩] [] []]⟩
  let .ok compiled := Run.compile source | return false
  let extra : Core.Module.SeededCall.Bindings :=
    [("execute", .builtin .exec), ("TypeError", .exceptionClass .typeError)]
  let space : Namespace := match placement with
    | .builtin => ⟨[], extra⟩
    | .preamble => ⟨extra, []⟩
  let reached := run space compiled
  let entries := [(.text (Core.Text.ofString "__builtins__"), .none),
    (.text (Core.Text.ofString "x"), .int 2), (.text (Core.Text.ofString "y"), .int 1)]
  let missing := Core.Closure.Class.typeError "'NoneType' object is not subscriptable"
  return reached.completion == .ok () && reached.heap.next == 1 &&
    reached.heap.dictionaryEntries? ⟨0⟩ == some entries &&
    reached.residual.lookupGlobal "alias" == some (.dictionary ⟨0⟩) &&
    reached.residual.lookupGlobal "result" == some .none &&
    reached.residual.lookupGlobal "caught" == some (.int 1) &&
    (reached.residual.lookupGlobal "error").isNone &&
    reached.calls.map (·.observation.result) == [.ok .none, .error (.raised (.runtime missing))]

#guard execGlobalsEvidence .builtin
#guard execGlobalsEvidence .preamble

open Core.Closure in
#guard match Executor.invokeStockExec .ordinary
    ⟨1, fun _ => some (.dictionaryData [(.text (Core.Text.ofString "__builtins__"), .none)]), [], []⟩
    some [.text (Core.Text.ofString "x = 1\n  pass"), .dictionary ⟨0⟩] with
  | .error .unsupportedPreparedCall reached =>
    reached.dictionaryEntries? ⟨0⟩ == some [(.text (Core.Text.ofString "__builtins__"), .none)]
  | _ => false

private def frameExecEvidence (placement : SeedPlacement) (suite : String)
    (completion : Except ModuleFailure Unit) : Bool := Id.run do
  let text (value : String) := Source.Expr.text (value.toList.map Char.val)
  let source : Source.Module := ⟨[
    .assign "g" (.dictionary [(some (text "Example"), .integer 1), (some (text "tail"), .integer 4)]),
    .assign "alias" (.name "g"),
    .assign "__builtins__" (.none_),
    .assign "result" (.call (.name "execute") [text suite, .name "g"])]⟩
  let .ok compiled := Run.compile source | return false
  let field (name : String) (value : Core.Module.Dictionary.NamespaceValue) :
      Core.Module.Dictionary.NamespaceEntry := (.text (Core.Text.ofString name), value)
  let initial := Core.Closure.Heap.empty.allocate
    (.namespaceDictionaryData [field "__name__" (.atom (.text (Core.Text.ofString "example_module"))),
      field "__build_class__" .buildClass])
  let extra : Core.Module.SeededCall.Bindings := [("execute", .builtin .exec)]
  let space : Namespace := match placement with
    | .builtin => ⟨[], extra⟩
    | .preamble => ⟨extra, []⟩
  let reached := runWithFrameBuiltins space compiled initial.2 ⟨initial.1.address⟩
  let .ok (.linkedClass definition) :=
    Core.Closure.Executor.readItemIndex reached.heap (.dictionary ⟨1⟩)
      (.text (Core.Text.ofString "Example")) | return false
  return reached.completion == completion && reached.heap.next == 3 &&
    definition.identity.address == 2 && definition.moduleName == Core.Text.ofString "example_module" &&
    reached.residual.lookupGlobal "alias" == some (.dictionary ⟨1⟩) &&
    reached.residual.lookupGlobal "__builtins__" == some .none &&
    reached.residual.lookupGlobal "result" == (if completion.isOk then some .none else none) &&
    reached.heap.namespaceDictionaryEntries? ⟨1⟩ ==
      some [field "Example" (.linkedClass 2), field "tail" (.atom (.int 4)),
        field "__builtins__" (.dictionary ⟨0⟩), field "saved" (.linkedClass 2)]

#guard frameExecEvidence .builtin
  "class Example: pass\nsaved = Example\nassert Example.__module__ == 'example_module'" (.ok ())
#guard frameExecEvidence .preamble
  "class Example: pass\nsaved = Example\nassert Example.__module__ == 'wrong'"
  (.error (.raised (.runtime .assertionError)))

private def superErrorEvidence (placement : SeedPlacement) : Bool := Id.run do
  let text := Source.Expr.text ("sample".toList.map Char.val)
  let call args := Source.Stmt.expression (.call (.name "probe") args)
  let source : Source.Module := ⟨[
    .try_ [call [.name "int", text]]
      [⟨some (.name "TypeError"), none,
        [.try_ [call [text]]
          [⟨some (.name "TypeError"), some "caught", [.assign "reached" (.integer 5)]⟩] [] []]⟩] [] [],
    .assert_ (.comparison (.name "reached") [(.eq, .integer 5)]) none]⟩
  let .ok compiled := Run.compile source | return false
  let extra : Core.Module.SeededCall.Bindings :=
    [("probe", .builtin .super), ("int", .builtin .int), ("TypeError", .exceptionClass .typeError)]
  let space : Namespace := match placement with
    | .builtin => ⟨[], extra⟩
    | .preamble => ⟨extra, []⟩
  let reached := run space compiled
  let mismatch := Core.Closure.Class.typeError
    "super(type, obj): obj (instance of str) is not an instance or subtype of type (int)."
  let first := Core.Closure.Class.typeError "super() argument 1 must be a type, not str"
  return reached.completion == .ok () && reached.heap.next == 0 &&
    reached.residual.lookupGlobal "reached" == some (.int 5) &&
    (reached.residual.lookupGlobal "caught").isNone &&
    reached.calls.map (·.observation.result) ==
      [.error (.raised (.runtime mismatch)), .error (.raised (.runtime first))]

#guard superErrorEvidence .builtin
#guard superErrorEvidence .preamble

open Core.Closure in
#guard match Class.invokeStockSuper Heap.empty some [.stockBuiltin .int, .bool false] with
  | .error .unsupportedPreparedCall => true
  | _ => false

open Core.Closure in
#guard match Class.invokeStockSuper Heap.empty some [.stockTypeClass, .stockBuiltin .int] with
  | .error .unsupportedPreparedCall => true
  | _ => false

private def rangeErrorEvidence (placement : SeedPlacement) : Bool := Id.run do
  let call expected arguments := Source.Stmt.expression
    (.call (.name "require") (.name expected :: .name "constructor" :: arguments))
  let source : Source.Module := ⟨[
    call "TypeError" [],
    call "ValueError" [.integer 1, .integer 2, .boolean false],
    .try_ [call "TypeError" [.integer 5]]
      [⟨some (.name "AssertionError"), none, [.assign "returned" (.integer 1)]⟩] [] []]⟩
  let .ok compiled := Run.compile source | return false
  let extra : Core.Module.SeededCall.Bindings :=
    [("require", .helper (.assertRaises (.text "did not raise exception"))),
     ("constructor", .builtin .range), ("TypeError", .exceptionClass .typeError),
     ("ValueError", .exceptionClass .valueError), ("AssertionError", .exceptionClass .assertionError)]
  let space : Namespace := match placement with
    | .builtin => ⟨[], extra⟩
    | .preamble => ⟨extra, []⟩
  let reached := run space compiled
  let arity := Core.Closure.Class.typeError "range expected at least 1 argument, got 0"
  let zero := Core.Closure.RuntimeError.raisedInstance
    (.message .valueError (Core.Text.ofString "range() arg 3 must not be zero"))
  return reached.completion == .ok () && reached.heap.next == 0 &&
    reached.residual.lookupGlobal "returned" == some (.int 1) &&
    reached.calls.map (fun call => (call.observation.result, call.observation.caught)) ==
      [(.ok .none, some (.runtime arity)), (.ok .none, some (.runtime zero)),
       (.error (.raised (.assertionError (.text "did not raise exception"))), none)]

#guard rangeErrorEvidence .builtin
#guard rangeErrorEvidence .preamble

open Core.Closure in
#guard Executor.prepareStockRange .empty some [.bool true, .int (-5), .int (-2)] ==
  .ok ⟨1, -5, -2⟩

open Core.Closure in
#guard match Executor.invokeStockRangeWith .ordinary Heap.empty some [.int (2 ^ 120)] with
  | .ok (.rangeRef .value identity) heap =>
    heap.next == 1 && Iterator.rangeCursor? heap .value identity == some ⟨0, 2 ^ 120, 1⟩
  | _ => false

open Core.Closure in
private def rangeBoundNextEvidence : Bool := Id.run do
  let .ok value constructed := Executor.invokeStockRangeWith .ordinary Heap.empty some
      [.int 5, .int (-1), .int (-2)] | return false
  let step := Executor.applyIteratorAction Executor.Preparation.ordinary
  let .ok iter acquired := step constructed (Iterator.acquire constructed value) | return false
  let .ok (.boundIteratorNext handle) := Iterator.bindNext acquired iter | return false
  let .ok (.int 5) first := step acquired (Iterator.advance acquired iter) | return false
  let .ok (.int 3) second := step first (Iterator.prepareBoundNext first handle []) | return false
  let .ok (.int 1) last := step second (Iterator.advance second iter) | return false
  let .error (.defined (.raisedInstance (.empty .stopIteration))) exhausted :=
    step last (Iterator.prepareBoundNext last handle []) | return false
  let .error (.defined (.raisedInstance (.empty .stopIteration))) repeated :=
    step exhausted (Iterator.advance exhausted iter) | return false
  repeated.next == 2 && Iterator.rangeCursor? repeated .iterator handle ==
    Iterator.rangeCursor? last .iterator handle

#guard rangeBoundNextEvidence

private def unboundPrintEvidence (placement : SeedPlacement) : Bool := Id.run do
  let source : Source.Module := ⟨[
    .functionDef "probe" [] [
      .expression (.call (.name "print") [.name "local_value"]),
      .assign "local_value" (.integer 1)] [] none,
    .expression (.call (.name "expect") [.name "UnboundLocalError", .name "probe"])]⟩
  let .ok compiled := Run.compile source | return false
  let extra : Core.Module.SeededCall.Bindings := [
    ("print", .builtin .print), ("UnboundLocalError", .exceptionClass .unboundLocalError),
    ("expect", .helper (.assertRaises (.text "did not raise exception")))]
  let space : Namespace := match placement with
    | .builtin => ⟨[], extra⟩
    | .preamble => ⟨extra, []⟩
  let reached := run space compiled
  let some (.function probe) := reached.residual.lookupGlobal "probe" | return false
  let error := Core.Closure.RuntimeError.unboundLocal 0
  let diagnostic := Core.Closure.ExceptionInstance.message .unboundLocalError
    (Core.Text.ofString "cannot access local variable 'local_value' where it is not associated with a value")
  return reached.completion == .ok () && reached.heap.next == 0 &&
    reached.calls.map (fun call => (call.observation.result, call.observation.caught)) ==
      [(.ok .none, some (.runtime error))] &&
    compiled.unboundException? probe.code.key error == some diagnostic

#guard unboundPrintEvidence .builtin
#guard unboundPrintEvidence .preamble

private def augAssignEvidence (divisor : Int) (expected : Int) (completion : Except ModuleFailure Unit) :
    Bool := Id.run do
  let source : Source.Module := ⟨[
    .assign "x" (.integer 17),
    .assign "alias" (.name "x"),
    .functionDef "rhs" [] [
      .globalDecl ["x"], .assign "x" (.integer 90), .return_ (some (.integer divisor))] [] none,
    .augAssign "x" .floorDiv (.call (.name "rhs") []),
    .assign "tail" (.integer 1)]⟩
  let .ok compiled := Run.compile source | return false
  let reached := run Namespace.empty compiled
  return reached.completion == completion &&
    reached.residual.lookupGlobal "x" == some (.int expected) &&
    reached.residual.lookupGlobal "alias" == some (.int 17) &&
    reached.residual.lookupGlobal "tail" == (if completion.isOk then some (.int 1) else none)

#guard augAssignEvidence 5 3 (.ok ())
#guard augAssignEvidence 0 90 (.error (.raised (.runtime (.raisedInstance
  (.message .zeroDivisionError (Core.Text.ofString "integer division or modulo by zero"))))))

#guard
  let source : Source.Module := ⟨[.assign "x" (.integer 3), .augAssign "x" .trueDiv (.integer 6),
    .assert_ (.comparison (.name "x") [(.eq, .floatDecimal 5 (-1))]) none]⟩
  match Run.compile source with
  | .ok compiled => (run Namespace.empty compiled).completion.isOk
  | .error _ => false

private def tupleAugmentEvidence (op : Source.BinaryOperator) (right : Source.Expr)
    (items : List Core.Module.TupleDispatch.Element) : Bool := Id.run do
  let source : Source.Module := ⟨[
    .assign "value" (.tuple [.integer 1, .integer 2]),
    .assign "saved" (.name "value"),
    .augAssign "value" op right,
    .expression (.call (.name "check") [.comparison (.name "value") [(.isNot, .name "saved")]])]⟩
  let .ok compiled := Run.compile source | return false
  return [SeedPlacement.builtin, .preamble].all fun placement => Id.run do
    let extra : Core.Module.SeededCall.Bindings := [("check", .helper .assertTrue)]
    let space : Namespace := match placement with
      | .builtin => ⟨[], extra⟩
      | .preamble => ⟨extra, []⟩
    let reached := run space compiled
    let some (.tupleObject result) := reached.residual.lookupGlobal "value" | return false
    return reached.completion == .ok () && result.contents == items &&
      reached.heap.tupleWitness? result == some .allocated &&
      reached.residual.lookupGlobal "saved" == some (.tupleObject ⟨some 0, [.int 1, .int 2]⟩) &&
      reached.calls.map (fun call => (call.callee, call.observation.result)) == [("check", .ok .none)]

#guard tupleAugmentEvidence .add (.tuple [.integer 3]) [.int 1, .int 2, .int 3]
#guard tupleAugmentEvidence .mul (.integer 2) [.int 1, .int 2, .int 1, .int 2]

private def localImportEvidence (placement : SeedPlacement) : Bool := Id.run do
  let support : Source.Module := ⟨[.assign "x" (.integer 5)]⟩
  let some manifest := LocalModules.Manifest.check
    [⟨"sample", "/manifest/sample.py", support⟩, ⟨"other", "/manifest/other.py", support⟩]
    | return false
  let source : Source.Module := ⟨[
    .importModule ⟨"sample", none⟩, .importModule ⟨"sample", some "alias"⟩,
    .importModule ⟨"other", some "distinct"⟩,
    .assert_ (.comparison (.name "sample") [(.is_, .name "alias")]) none,
    .assert_ (.comparison (.name "alias") [(.isNot, .name "distinct")]) none,
    .assert_ (.comparison (.attribute (.name "alias") "x") [(.eq, .integer 5)]) none,
    .assign "late" (.integer 9),
    .try_ [
      .importFrom ["sample"] 0 [⟨"x", some "early"⟩, ⟨"absent", none⟩, ⟨"x", some "late"⟩],
      .assert_ (.boolean false) none]
      [⟨some (.name "ImportError"), some "caught", [.assign "saved" (.name "caught")]⟩]
      [] [.assign "cleanup" (.name "early")]]⟩
  let .error .localModulesRequired := Run.compile source | return false
  let .ok compiled := Run.compileWithLocalModules source (some manifest) | return false
  let extra : Core.Module.SeededCall.Bindings := [("ImportError", .exceptionClass .importError)]
  let space : Namespace := match placement with
    | .builtin => ⟨[], extra⟩
    | .preamble => ⟨extra, []⟩
  let initial := (Run.seed .empty).bindGlobal "ImportError" (.exceptionClass .importError)
  let (_, state) := Run.runPrefix compiled.table 128 (.ready initial compiled.instructions)
  let .finished ordinary .normal := state | return false
  let seeded := run space compiled
  let caught := Core.Closure.ExceptionInstance.message .importError
    (Core.Text.ofString "cannot import name 'absent' from 'sample' (/manifest/sample.py)")
  let expected := [("early", some (.int 5)), ("late", some (.int 9)), ("cleanup", some (.int 5)),
    ("saved", some (.exceptionInstance caught)), ("caught", none), ("absent", none)]
  return seeded.completion.isOk && seeded.calls.isEmpty &&
    expected.all (fun (name, value) =>
      (ordinary.globals name).map seededValue == value && seeded.residual.lookupGlobal name == value)

#guard localImportEvidence .builtin
#guard localImportEvidence .preamble

#guard (LocalModules.Manifest.check [⟨"a", "a.py", ⟨[.expression (.name "side_effect")]⟩⟩]).isNone
#guard (LocalModules.Manifest.check [⟨"a", "a.py", ⟨[]⟩⟩, ⟨"a", "other.py", ⟨[]⟩⟩]).isNone

private def packageImportEvidence : Bool := Id.run do
  let member receiver field := Source.Expr.attribute receiver field
  let eq left right := Source.Stmt.assert_ (.comparison left [(.eq, right)]) none
  let same left right := Source.Stmt.assert_ (.comparison left [(.is_, right)]) none
  let text (name : String) := Source.Expr.text (name.toList.map Char.val)
  let support : Source.Module := ⟨[
    .assign "x" (.integer 5), .assign "z" (.integer 6),
    .assign "__all__" (.list_ [text "z", text "missing", text "x"])]⟩
  let parent : Source.Module := ⟨[.assign "leaf" (.integer 4)]⟩
  let some manifest := LocalModules.Manifest.check
    [⟨"pack.leaf", "/manifest/pack/leaf.py", support⟩]
    [⟨"pack", "/manifest/pack/__init__.py", parent⟩] | return false
  let source : Source.Module := ⟨[
    .importModule ⟨"pack", some "savedParent"⟩,
    eq (member (.name "savedParent") "leaf") (.integer 4),
    .importModule ⟨"pack.leaf", none⟩,
    same (.name "pack") (.name "savedParent"),
    .importModule ⟨"pack.leaf", some "savedLeaf"⟩,
    same (member (.name "savedParent") "leaf") (.name "savedLeaf"),
    eq (member (member (.name "pack") "leaf") "z") (.integer 6),
    .assign "x" (.integer 9),
    .try_ [.importStar ["pack", "leaf"] 0, .assert_ (.boolean false) none]
      [⟨some (.name "AttributeError"), some "caught", [.assign "saved" (.name "caught")]⟩]
      [] [.assign "cleanup" (.name "z")]]⟩
  let .ok compiled := Run.compileWithLocalModules source (some manifest) | return false
  let space : Namespace := ⟨[], [("AttributeError", .exceptionClass .attributeError)]⟩
  let initial := (Run.seed .empty).bindGlobal "AttributeError" (.exceptionClass .attributeError)
  let (_, state) := Run.runPrefix compiled.table 128 (.ready initial compiled.instructions)
  let .finished ordinary .normal := state | return false
  let seeded := run space compiled
  let error := Core.Closure.ExceptionInstance.message .attributeError
    (Core.Text.ofString "module 'pack.leaf' has no attribute 'missing'")
  let expected := [("z", some (.int 6)), ("x", some (.int 9)), ("cleanup", some (.int 6)),
    ("saved", some (.exceptionInstance error)), ("leaf", none), ("caught", none), ("missing", none)]
  return seeded.completion.isOk && seeded.calls.isEmpty && seeded.heap.next == 1 &&
    ordinary.heap.next == 1 &&
    expected.all (fun (name, value) =>
      seeded.residual.lookupGlobal name == value && (ordinary.globals name).map seededValue == value)

#guard packageImportEvidence

#guard (LocalModules.Manifest.check [⟨"orphan.leaf", "leaf.py", ⟨[]⟩⟩]).isNone
#guard (LocalModules.Manifest.check [⟨"flat", "flat.py", ⟨[.assign "__all__" (.list_ [.integer 1])]⟩⟩]).isNone
#guard (Source.analyze ⟨[.functionDef "f" [] [.importStar ["pkg", "leaf"] 0]]⟩).isOk == false

private def rejectsUnsupportedImport (statement : Source.Stmt) : Bool := Id.run do
  let some manifest := LocalModules.Manifest.check
    [⟨"pack.leaf", "leaf.py", ⟨[]⟩⟩] [⟨"pack", "__init__.py", ⟨[]⟩⟩] | return false
  return !(Run.compileWithLocalModules ⟨[statement]⟩ (some manifest)).isOk

#guard rejectsUnsupportedImport (.importStar ["pack", "leaf"] 0)
#guard rejectsUnsupportedImport (.importStar ["pack"] 0)
#guard rejectsUnsupportedImport (.importFrom ["pack", "leaf"] 1 [⟨"x", none⟩])
#guard rejectsUnsupportedImport (.importModule ⟨"pack.leaf.more", none⟩)

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded
