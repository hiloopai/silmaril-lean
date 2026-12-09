module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.HostCatchChecks

open Lists Functions Modules

private def file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def host : Lowering.Resolve.Profile := { host := [.catchError, .report] }
private def scratch := Comprehensions.expressionSlot
private def sentinel : Lists.Value := .scalar (.int 41)
private def seed := "prior".toUTF8.data
private def caller : State :=
  ({ iterators := [91, 91], reports := some #[seed] } : State).write scratch sentinel

private def restored (state : State) : Bool :=
  state.iterators == caller.iterators && (state.bindingValue scratch).toOption == some sentinel

private def run (source : String) (resolve : Lowering.Resolve.Profile := host)
    (state : State := caller) : Except IntakeError (Modules.Result Published) := do
  let parsed ← (parseUtf8WithQuotedDefaults file source.toUTF8).mapError .frontend
  (Resolve.runModule parsed.toCommands (fun _ => none) state (profile := resolve)).mapError .validation

private def escaped := "events = []
def maker(n):
  def f():
    for x in [n, 8]:
      events.append(x)
      error(x)
      fail(\"made\", x, sep=\":\")
  return f
cb = maker(4)
first = catch(cb)
out = catch(fn=cb)
events.append(5)
"

#guard match run escaped with
  | .ok (.ok published state) =>
    restored state && state.reports == some #[seed, #[52], #[52]] &&
    published.exports.lookup "first" == some (.string "fail: made:4") &&
    published.exports.lookup "out" == some (.string "fail: made:4") &&
    match published.exports.lookup "events" with
    | some (.list address) => (state.heap[address]?.map Cell.contents) ==
        some (.list [.scalar (.int 4), .scalar (.int 4), .scalar (.int 5)])
    | _ => false
  | _ => false

#guard match run "def f():\n  error(1)\n  return 9\nout = catch(f)\n" with
  | .ok (.ok p state) => restored state && state.reports == some #[seed, #[49]] &&
      p.exports.lookup "out" == some (.scalar .none)
  | _ => false

#guard match run "out = catch(fail(\"operand\"))\n" with
  | .ok (.error (.runtime (.explicitFail bytes)) state) =>
    bytes == "fail: operand".toUTF8.data && restored state && state.reports == caller.reports
  | _ => false

#guard match run "out = catch(lambda: 1)\n" {} with
  | .error (.validation (.expression (.lexical (.undefinedName "catch")))) => true
  | _ => false

#guard match run "def f(): return catch(f)\nout = catch(f)\n" with
  | .ok (.error (.runtime (.recursiveCall _)) state) => restored state && state.reports == caller.reports
  | _ => false

#guard match run r#"events = []
def mark(tag, value): events.append(tag); return value
def f():
  error(6)
  return mark(1, b"x")[mark(2, -2)]
out = (catch(f), catch(lambda: b""[0]), catch(lambda: b"x"[-1]))
events.append(3)
"# with
  | .ok (.ok published state) =>
    let diagnostic := Lists.Value.string "bytes index -2 out of range [-1:0]"
    let empty := Lists.Value.string "index 0 out of range: empty bytes"
    restored state && state.reports == some #[seed, #[54]] &&
      match published.exports.lookup "out", published.exports.lookup "events" with
      | some (.tuple tuple), some (.list events) =>
        (state.heap.tupleFields tuple).toOption == some [diagnostic, empty, .scalar .none] &&
        (state.heap[events]?.map Cell.contents) == some (.list ([1, 2, 3].map fun n => .scalar (.int n)))
      | _, _ => false
  | _ => false

-- Even the same original index and size cannot turn an untagged fault into
-- a bytes message. Conversion overflow is also outside the projection.
#guard match run "out = catch(lambda: \"goodbye\"[100])\n" with
  | .ok (.error (.runtime (.indexRange 100 7)) state) => restored state && state.reports == caller.reports
  | _ => false

#guard match run "out = catch(lambda: b\"x\"[2147483648])\n" with
  | .ok (.error (.runtime (.bytesIndexOverflow 2147483648)) state) => restored state && state.reports == caller.reports
  | _ => false

-- Diagnostic delivery checks its own limit even for a reached error value
-- constructed directly by a checked client rather than by the `fail` renderer.
#guard match Builtins.Catch.finish (.error (.explicitFail (Array.replicate 65537 120)) caller) with
  | .error (.sequenceSizeLimit 65537) state => restored state && state.reports == caller.reports
  | _ => false

private def producer : Loader.ConfiguredEntry :=
  ⟨⟨"def attempt(f): return catch(f)\n".toUTF8, []⟩, host⟩
private def consumer (body : String) : Loader.ConfiguredEntry :=
  ⟨⟨("load(\"producer.star\", \"attempt\")\n" ++ body).toUTF8, [("producer.star", 0)]⟩, {}⟩

#guard match Loader.prepareConfigured file #[producer, consumer "out = attempt(lambda: fail(\"linked\"))\n"] with
  | .ok graph => match graph.load 1 { runtime := caller } with
    | .ok p session => restored session.runtime && session.runtime.reports == caller.reports &&
        p.exports.lookup "out" == some (.string "fail: linked")
    | _ => false
  | _ => false

#guard match Loader.prepareConfigured file #[producer, consumer r#"first = attempt(lambda: b"\x00\xff" + "!")
out = attempt(lambda: "é"[0] + b"\xff")
"#] with
  | .ok graph => match graph.load 1 { runtime := caller } with
    | .ok p session => restored session.runtime && session.runtime.reports == caller.reports &&
        p.exports.lookup "first" == some (.string "unknown binary op: bytes + string") &&
        p.exports.lookup "out" == some (.string "unknown binary op: string + bytes")
    | _ => false
  | _ => false

#guard match run "out = catch(lambda: b\"a\" + 1)\n" with
  | .ok (.error (.runtime (.scalarOperation (.binaryType .add))) state) => restored state
  | _ => false

#guard match Loader.prepareConfigured file #[producer, consumer "out = catch(lambda: 1)\n"] with
  | .error (.intake 1 (.validation (.expression (.lexical (.undefinedName "catch"))))) => true
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.HostCatchChecks
