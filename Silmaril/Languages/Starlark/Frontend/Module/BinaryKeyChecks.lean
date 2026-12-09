module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.BinaryKeyChecks

open Lists Functions Modules

private def file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def seed : Array (Array UInt8) := #[#[0, 255]]
private def scratch := Comprehensions.expressionSlot
private def marker : Lists.Value := .scalar (.int 44)
private def caller := ({ iterators := [91, 91], reports := some seed } : State).write scratch marker

private def display (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def observe (source : String) (result : Option String) (fault : Lists.Error → Bool := fun _ => false)
    (events : Option String := none) (check : State → Bool := fun _ => true)
    (host : List HostBuiltin := []) : Bool := Id.run do
  let .ok parsed := parseUtf8WithQuotedDefaults file source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands (profile := {host}) | return false
  let (err, state) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (result.isSome, state)
    | .error (.runtime e) state => (result.isNone && fault e, state)
    | .error _ state => (false, state)
  let reached := { state with slots := (enter resolved.source caller).slots }
  err && display reached "out" == result && display reached "events" == events && check reached &&
    state.iterators == caller.iterators && state.reports == some seed &&
    (state.bindingValue scratch).toOption == some marker

#guard observe r#"d = {b"": 1, "": 2, b"\0": 3, "\0": 4, b"\xc3": 5, "é"[0]: 6}
out = (d[b""], d[""], d[b"\0"], d["\0"], d[b"\xc3"], d["é"[0]], b"\xff" not in d, d.get(b"\xff", 7), len(d))
"# (some "(1, 2, 3, 4, 5, 6, True, 7, 6)")

#guard observe r#"d = {b"a": 1, "a": 2, b"b": 3}
d[b"\x61"] = 4
d.update([(b"b", 5), (b"\xff", 6), (b"\x61", 7)])
old = d.setdefault(b"a", 8)
new = d.setdefault(b"\0", 9)
gone = d.pop(b"b")
row = d.popitem()
keys = [k for k in d]
out = (old, new, gone, type(row[0]), ord(row[0]), row[1], type(keys[0]), ord(keys[1]), ord(keys[2]), d.values(), d.pop(b"missing", 10))
"# (some "(7, 9, 5, \"bytes\", 97, 7, \"string\", 255, 0, [2, 6, 9], 10)")

#guard observe r#"events = []
def mark(tag, v): events.append(tag); return v
out = {mark(1, b"x"): mark(2, 5), mark(3, b"\x78"): mark(4, 6), mark(9, b""): 0}
"# none (· == .duplicateKey (.bytes #[120])) (some "[1, 2, 3, 4]")

#guard observe "d = {b'x': 1}\nout = d[b'y']\n" none (· == .missingKey (.bytes #[121]))

#guard observe r#"d = {b"x": 3}
_freeze(d)
out = (d[b"x"], d.setdefault(b"x", 9), b"x" in d, d.get(b"y", 7))
"# (some "(3, 3, True, 7)") (host := [.freeze])

#guard observe r#"d = {b"x": 3}
events = []
def mark(tag, v): events.append(tag); return v
def change():
  for k in d:
    _freeze(d)
    d[mark(1, k)] = mark(2, 7)
change()
"# none (fun | .frozen _ => true | _ => false) (some "[2, 1]")
  (fun state => match state.bindingValue (globalSlot "d") with
    | .ok (.dict address) => state.heap[address]?.any fun cell => cell.frozen && decide (cell.contents =
        .dict [⟨.bytes #[120], [.binary #[120]], .scalar (.int 3)⟩])
    | _ => false) (host := [.freeze])

#guard observe "out = {(b'x',): 1}\n" none (fun | .unhashableKey (.tuple _) => true | _ => false)
#guard observe "out = {((b'x',),): 1}\n" none (fun | .unhashableKey (.tuple _) => true | _ => false)
#guard observe "out = {(1, ('x',)): 7}[(1, ('x',))]\n" (some "7")

end Silmaril.Languages.Starlark.Frontend.Module.BinaryKeyChecks
