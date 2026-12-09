module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Thms
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.FrozenListAppendChecks

open Lists Functions Modules

private def int (n : Int) : Lists.Value := .scalar (.int n)
private def listCell (rows : List Lists.Value) (frozen : Bool) : Cell := ⟨.list rows, frozen⟩
private def scratch := Comprehensions.expressionSlot
private def caller := ({iterators := [99,99], reports := some #[#[0,255]]} : State).write scratch (int 31)
private def message := "append: cannot append to frozen list".toUTF8.data
private def stateOk (state : State) : Bool :=
  state.iterators == caller.iterators && state.reports == caller.reports &&
    (state.bindingValue scratch).toOption == some (int 31)

-- Keywords win over arity, then the guard sees the original address. Even
-- a frozen and simultaneously active list leaves all state as delivered.
#guard Id.run do
  let state := {caller with heap := #[listCell [int 4] true], iterators := [0,0]}
  let call (actual : Actual) := Builtins.invoke (.listAppend 0) actual state
  let .error (.builtinKeyword (.listAppend 0) "x") _ := call ⟨[], [("x", int 5)]⟩ | return false
  let .error (.builtinArity (.listAppend 0) 1 1 0) _ := call ⟨[], []⟩ | return false
  let .error (.frozenListAppend 0) refused := call ⟨[int 5], []⟩ | return false
  let .error (.frozen 0) _ := appendAt 0 (int 5) state | return false
  let .ok caught resumed := Builtins.Catch.finish (call ⟨[int 5], []⟩) | return false
  return caught.stringBytes? == some message && refused.heap == state.heap && resumed.heap == state.heap &&
    refused.iterators == [0,0] && resumed.iterators == [0,0] && resumed.reports == state.reports &&
    (resumed.bindingValue scratch).toOption == some (int 31) &&
    (Builtins.Catch.errorBytes? (.frozen 0)).isNone && (Builtins.Catch.errorBytes? (.activeIteration 0)).isNone

private def preamble := r#"events = []
def note(n, value): events.append(n); return value
def f(x=[0]): return x
base = f()
base.append(1)
alias = f()
saved = alias.append
_freeze(f)
"#

private def run (body : String) : Except IntakeError (Modules.Result Published) := do
  let file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
  let parsed ← (parseUtf8WithListDefaults file (preamble ++ body).toUTF8).mapError .frontend
  (Resolve.runModule parsed.toCommands (fun _ => none) caller (profile := {host := [.freeze, .catchError]})).mapError .validation

private def aliasRows (pub : Published) (state : State) (rows : List Lists.Value) : Bool := Id.run do
  let some (.list a) := pub.exports.lookup "base" | return false
  let some (.function f) := pub.exports.lookup "f" | return false
  let .ok closure _ := getClosure f state | return false
  let some (.list events) := pub.exports.lookup "events" | return false
  return pub.exports.lookup "alias" == some (.list a) && closure.defaults.map Prod.snd == [.list a] &&
    state.heap[a]? == some (listCell [int 0, int 1] true) && state.heap[events]? == some (listCell rows true)

-- Caught source with a staged argument and saved default alias. Neither the
-- guard fault nor the comprehension rolls back the already reached writes.
#guard match run "out=catch(lambda: note(1,saved)([note(n,n) for n in [2,3]]))\nafter=2\n" with
  | .ok (.ok pub reached) => stateOk reached && aliasRows pub reached [int 1, int 2, int 3] &&
    (pub.exports.lookup "out").bind Lists.Value.stringBytes? == some message &&
    pub.exports.lookup "after" == some (int 2)
  | _ => false

-- No catch: same typed fault, no successor; the staged comprehension's
-- earlier updates and the frozen receiver are retained.
#guard match run "out=note(1,f()).append([note(n,n) for n in [2,3]])\nevents.append(4)\n" with
  | .ok (.error (.runtime (.frozenListAppend address)) reached) =>
    stateOk reached && reached.heap[address]? == some (listCell [int 0,int 1] true) &&
      reached.heap.contains (listCell [int 1, int 2, int 3] false)
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.FrozenListAppendChecks
