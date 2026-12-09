module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Lists
open Modules (globalSlot)

public def elemsIterationSource : String := r#"
view = "Aé🙂z".elems()

def drain():
    seen = []
    for elem in view:
        seen.append(elem)
    return seen

def early(outer):
    for n in outer:
        for elem in view:
            if elem == "A":
                continue
            return elem

def stop(outer):
    for n in outer:
        for elem in view:
            break
        break
    outer.append(2)

def take(first, *rest):
    return rest

def add_all():
    result = []
    result += view
    return result

held = [1]
picked = early(held)
stop(held)
first = drain()
second = drain()
nested = [elem for n in "01".elems() for elem in view]
empty = [elem for elem in "".elems()]
short = "é".elems()
interleaved = [right for left in short for right in short if left == right]
a, b = "é".elems()
unpacked = [a, b]
spread = list(take("fixed", *view, **{}))
extended = []
extended.extend(view)
augmented = add_all()
keys = list({elem: elem for elem in view})
pairs = {}
pairs.update(["é".elems()])
updated = pairs[a]
ok = any(view) and all(view) and not any("".elems()) and all("".elems()) and "x".join("AZ".elems()) == "AxZ"
"#

private def singletonBytes (bytes : List UInt8) : List (Option (Array UInt8)) :=
  bytes.map fun byte => some #[byte]

private def checksIteration : Bool := Id.run do
  let .ok (.ok published final) := runUtf8 elemsIterationSource.toUTF8 | return false
  let get (name : String) := published.exports.lookup name
  let fields (name : String) : Option (List Lists.Value) := do
    let .list address ← get name | none
    let ⟨.list values, _⟩ ← final.heap[address]? | none
    return values
  let observes (name : String) (bytes : List UInt8) :=
    (fields name |>.map (·.map Lists.Value.stringBytes?)) == some (singletonBytes bytes)
  let bytes : List UInt8 := [65,195,169,240,159,153,130,122]
  return ["first", "second", "spread", "extended", "augmented", "keys"].all (observes · bytes) &&
    observes "nested" (bytes ++ bytes) && observes "empty" [] && observes "interleaved" [195,169] && observes "unpacked" [195,169] &&
    (get "picked" >>= Lists.Value.stringBytes?) == some #[195] &&
    (get "updated" >>= Lists.Value.stringBytes?) == some #[169] &&
    fields "held" == some [.scalar (.int 1), .scalar (.int 2)] &&
    get "ok" == some (.scalar (.bool true)) && final.iterators.isEmpty

#guard checksIteration

public def elemsFaultSetup : String := r#"
events = []
def note(value):
    events.append(value)
    return value
def take(x):
    return x
"#

public def elemsUnpackFault : String := elemsFaultSetup ++ r#"
guarded = [1]
target = ["x", "y", "z"]
def fault():
    for n in guarded:
        for byte in "é".elems():
            target[0], (target[1], target[2]) = (note(byte), "a".elems())
            note("unreached")
out = fault()
"#

public def elemsLongUnpackFault : String := elemsFaultSetup ++
  "a, b = note('🙂'.elems())\n"

public def elemsArityFault : String := elemsFaultSetup ++
  "out = take(*note('é'.elems()))\n"

public def elemsMappingFault : String := elemsFaultSetup ++
  "out = take(*note('é'.elems()), **note(9))\n"

public def elemsPlainStringFault : String := elemsFaultSetup ++
  "out = take(*note('é'))\n"

public def elemsUpdateFault : String := elemsFaultSetup ++
  "out = {}.update(note('é'.elems()))\n"

public def elemsJoinReassembly : String :=
  "out = ''.join('é'.elems())\n"

private def readFields (state : State) (name : String) : Option (List Lists.Value) := do
  let .ok (.list addr) := state.bindingValue (globalSlot name) | none
  let ⟨.list values, _⟩ ← state.heap[addr]? | none
  return values

private def checksFault (source : String) (check : Error → State → Bool) : Bool := Id.run do
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let localFrame := { reached with slots := (Modules.enter resolved.source caller).slots }
  return reached.iterators == [91] &&
    (localFrame.bindingValue (globalSlot "out")).toOption.isNone && check error localFrame

#guard checksFault elemsUnpackFault fun error state =>
  let first := Lists.Value.ofStringBytes #[195]
  error == .unpackArity 2 1 && readFields state "events" == some [first] &&
    readFields state "target" == some [first, .string "y", .string "z"]

#guard checksFault elemsLongUnpackFault fun error state =>
  error == .unpackArity 2 4 && readFields state "events" ==
    some [.stringElems #[240,159,153,130]] &&
    (state.bindingValue (globalSlot "a")).toOption.isNone &&
    (state.bindingValue (globalSlot "b")).toOption.isNone

#guard checksFault elemsArityFault fun error state =>
  error == .arity 1 2 && readFields state "events" == some [.stringElems #[195,169]]

#guard checksFault elemsMappingFault fun error state =>
  error == .invalidStarStar && readFields state "events" ==
    some [.stringElems #[195,169], .scalar (.int 9)]

#guard checksFault elemsPlainStringFault fun error state =>
  error == .invalidStar && readFields state "events" == some [.string "é"]

#guard checksFault elemsUpdateFault fun error state =>
  error == .dictionaryUpdatePairType 0 (Lists.Value.ofStringBytes #[195]) &&
    readFields state "events" == some [.stringElems #[195,169]]

#guard match runUtf8 elemsJoinReassembly.toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (.string "é")
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module
