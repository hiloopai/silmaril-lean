module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.BareTupleValueChecks

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Modules

private def profile : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def bytes (span : Span) : Nat × Nat := (span.start.byte, span.stop.byte)

-- Use original byte positions (multibyte comment and CRLF) for the new tuple
-- and both child applications; no synthetic parentheses enter the source.
#guard Id.run do
  let source := "# é\r\nout = n(1), n(2)\r\n".toUTF8
  let .ok [raw] := parseFileUtf8WithBareTupleValues profile source | return false
  let .assignCall "out" (.tuple whole [left,right]) := raw.command | return false
  let .ok normalized := parseUtf8WithBareTupleValues profile source | return false
  let [location] := normalized.commands | return false
  let .assign "out" (.tuple [_,_]) := location.command | return false
  return bytes raw.span == (6,22) && bytes whole == (12,22) && [bytes left.span, bytes right.span] == [(12,16),(18,22)] &&
    location.application.isNone && location.applications.map (bytes ∘ ApplicationSpans.span) == [(12,16),(18,22)]

-- A lambda body consumes a test, not the comma separating tuple elements.
#guard Id.run do
  let .ok result := parseUtf8WithBareTupleValues profile
    "def make(x): return lambda: x, lambda y: y if y else x\nt=make(4)\nout=(t[0](),t[1](0),t[1](6))\n".toUTF8 | return false
  let .ok (.ok pub reached) := result.run | return false
  let some (.tuple a) := pub.exports.lookup "out" | return false
  match tupleElements a reached with
  | .ok rows _ => rows == [.scalar (.int 4),.scalar (.int 4),.scalar (.int 6)]
  | _ => false

#guard ["out=1,\n", "out=1,,2\n", "def f(): return 1,\n", "1,2\n",
    "def f(x=(1,2)): return x\n", "out={1,2:3}\n"].all
  (fun source => (parseUtf8WithBareTupleValues profile source.toUTF8).isOk == false)

private def dest : Binding := ⟨.local, "target"⟩
private def item (n : Int) : Lists.Value := .scalar (.int n)
private def log : Binding := ⟨.local, "events"⟩
private def mark (n : Int) : Comprehensions.Expression :=
  .plain (.atom (.append (.read (.bound log)) (.scalar (.int n))))
private def stop : Comprehensions.Expression :=
  .plain (.call (.atom (.builtin .fail)) [.atom (.string "tuple item")] [] none none)

-- The reached writes survive, the target's old value stays, no tuple (or
-- suffix) is produced, and outer duplicate guards/reports survive staging.
#guard Id.run do
  let state := ({heap := #[⟨.list [],false⟩], iterators := [99,99], reports := some #[#[0]]} : State)
      |>.write dest (item 8) |>.write log (.list 0)
  let expression : Comprehensions.Expression := .tupleDisplay [mark 1, stop, mark 3]
  let verify := fun body => match Functions.run #[] body state with
    | .error (.explicitFail message) next => message == "fail: tuple item".toUTF8.data &&
        next.heap == #[⟨.list [item 1],false⟩] && next.iterators == [99,99] && next.reports == state.reports &&
        (next.bindingValue dest).toOption == some (item 8)
    | _ => false
  return [expression.body dest, expression.lower dest 4, expression.returnCode Comprehensions.directStages,
    expression.returnCode (Comprehensions.loweredStages 4)].all verify

end Silmaril.Languages.Starlark.Frontend.Module.BareTupleValueChecks
