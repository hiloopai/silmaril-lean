module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Lists
open Modules (globalSlot)

private def joinSource : String := r#"
view = "é".elems()
lead = view[0]
tail = view[1]
reassembled = "".join(view)
mixed = "".join(["A", lead, tail, "🙂", "雪", "z"])
recovered = lead.join(["", tail])
invalid = lead.join(["A", "z"])
reused = invalid.join(["L", "R"])
mixed_invalid = "".join([tail, "雪", lead])
empty = lead.join([])
singleton = tail.join([lead])
at_cap = lead.join(["a"*65535, ""])

def saved_join(receiver):
    saved = receiver.join
    receiver = "other"
    return saved(*[[lead, "z"]], **{})

saved = saved_join(tail)

def guarded_join():
    parts = [lead, tail]
    for part in parts:
        if "".join(parts) != "é":
            return "fault"
        break
    parts.append("z")
    return "".join(parts)

guarded = guarded_join()
ok = type(invalid) == "string" and type(at_cap) == "string" and len(at_cap) == 65536
"#

private def observed (value : Option Lists.Value) (bytes : Array UInt8) (raw : Bool) : Bool :=
  match value with
  | some (.string text) => !raw && text.toUTF8.data == bytes
  | some (.rawString text) => raw && text.bytes == bytes
  | _ => false

#guard match runUtf8 joinSource.toUTF8 with
  | .ok (.ok published reached) =>
    let get (name : String) := published.exports.lookup name
    [("reassembled", #[195,169], false), ("mixed", "Aé🙂雪z".toUTF8.data, false),
      ("recovered", #[195,169], false), ("invalid", #[65,195,122], true),
      ("reused", #[76,65,195,122,82], true),
      ("mixed_invalid", #[169] ++ "雪".toUTF8.data ++ #[195], true),
      ("empty", #[], false), ("singleton", #[195], true), ("saved", #[195,169,122], false),
      ("guarded", #[195,169,122], false), ("at_cap", Array.replicate 65535 97 ++ #[195], true)].all
        (fun (name, bytes, raw) => observed (get name) bytes raw) &&
      get "ok" == some (.scalar (.bool true)) && reached.iterators.isEmpty
  | _ => false

private def setup : String := r#"
events = []
raw = "é".elems()[0]

def note(tag, value):
    events.append(tag)
    return value
"#

private def typeFault : String := setup ++ r#"
pieces = ["a"*65536, "é".elems()[1], False, 7]
def argument():
    pieces[1] = note(2, raw)
    return note(3, pieces)
out = note(1, raw).join(argument())
"#

private def sizeFault : String := setup ++
  "pieces = ['a'*65536, '']\nout = note(1, raw).join(note(2, pieces))\n"

private def keywordFault : String := setup ++
  "out = note(1, raw).join(note(2, 9), note(3, False), x=note(4, 7))\n"

private def arityFault : String := setup ++
  "out = note(1, raw).join(note(2, 9), note(3, False))\n"

private def iterableFault : String := setup ++
  "out = note(1, raw).join(note(2, raw))\n"

public def rawJoinFixtures : List (String × String) :=
  [("results", joinSource), ("type", typeFault), ("size", sizeFault),
    ("keyword", keywordFault), ("arity", arityFault), ("iterable", iterableFault)]

private def readsList (state : State) (name : String) : Option (List Lists.Value) := do
  let .ok (.list addr) := state.bindingValue (globalSlot name) | none
  let ⟨.list fields, false⟩ ← state.heap[addr]? | none
  return fields

private def checksFault (source : String) (trace : List Int) (check : Error → State → Bool) : Bool := Id.run do
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  return reached.iterators == caller.iterators &&
    readsList frame "events" == some (trace.map fun n => .scalar (.int n)) &&
    (frame.bindingValue (globalSlot "out")).toOption.isNone && check error frame

#guard checksFault typeFault [1,2,3] fun error frame =>
  error == .stringJoinElementType (.scalar (.bool false)) &&
  match readsList frame "pieces" with
  | some (_ :: raw :: _) => raw.stringBytes? == some #[195]
  | _ => false

#guard checksFault sizeFault [1,2] fun error _ =>
  error == .sequenceSizeLimit 65537

#guard checksFault keywordFault [1,2,3,4] fun error _ =>
  error == .builtinKeyword (.stringJoin #[195]) "x"

#guard checksFault arityFault [1,2,3] fun error _ =>
  error == .builtinArity (.stringJoin #[195]) 1 1 2

#guard checksFault iterableFault [1,2] fun error _ =>
  error == .builtinType (.stringJoin #[195]) (Lists.Value.ofStringBytes #[195])

end Silmaril.Languages.Starlark.Frontend.Module
