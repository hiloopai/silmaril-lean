module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Lists
open Modules (globalSlot)

/-- Same source for Lean and the pinned-Go byte observations. -/
public def stringElemsSource : String := r#"def capture():
    text = "Aé🙂z"
    saved = text.elems
    text = "other"
    return saved(*[], **{})

view = capture()
fields = list(view)
again = list(view)
pair = tuple(view)
empty = list("".elems())
ascii = list("AZ".elems())
raw = fields[2]
alias = view[2]
last = view[-1]
raw_fields = list(raw.elems())
keyed = {raw: 7}
tuple_keyed = {(raw,): 9}
ok = (type(view) == "string.elems" and len(view) == 8 and bool("".elems())
      and type(raw) == "string" and len(raw) == 1 and bool(raw)
      and raw == alias and raw != "©" and raw < "é"
      and raw[0] == raw and fields == again and pair == tuple(fields)
      and keyed[alias] == 7 and tuple_keyed[(alias,)] == 9 and last == "z"
      and view == "Aé🙂z".elems() and view != "é🙂".elems())
"#

private def checksBytes : Bool := Id.run do
  let .ok (.ok published final) := runUtf8 stringElemsSource.toUTF8 | return false
  let get (name : String) := published.exports.lookup name
  let some (.list first) := get "fields" | return false
  let some (.list second) := get "again" | return false
  let some (.tuple tuple) := get "pair" | return false
  let some (.list empty) := get "empty" | return false
  let some (.list ascii) := get "ascii" | return false
  let some (.list single) := get "raw_fields" | return false
  let some (.rawString raw) := get "raw" | return false
  let some ⟨.list fields, true⟩ := final.heap[first]? | return false
  return get "ok" == some (.scalar (.bool true)) && first != second &&
    fields.map Lists.Value.stringBytes? ==
      ([65, 195, 169, 240, 159, 153, 130, 122] : List UInt8).map (fun byte => some #[byte]) &&
    final.heap[second]? == some ⟨.list fields, true⟩ &&
    (final.heap.tupleFields tuple).toOption == some fields &&
    final.heap[empty]? == some ⟨.list [], true⟩ &&
    final.heap[ascii]? == some ⟨.list [.string "A", .string "Z"], true⟩ &&
    raw.bytes == #[169] && final.heap[single]? == some ⟨.list [.rawString raw], true⟩

#guard checksBytes

private def failsWith (code : String) (rejects : Error → Bool) : Bool := Id.run do
  let text := "events=[]\ndef note(x):\n  events.append(1)\n  return x\n" ++ code
  let .ok parsed := parseUtf8 text.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let .error (.runtime error) final :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source {} | return false
  let frame := { final with slots := (Modules.enter resolved.source {}).slots }
  let .ok (.list events) := frame.bindingValue (globalSlot "events") | return false
  return rejects error && final.heap[events]? == some ⟨.list [.scalar (.int 1)], false⟩ &&
    final.iterators.isEmpty && (frame.bindingValue (globalSlot "out")).toOption.isNone

#guard failsWith "out='é'.elems(note(1))" fun
  | .builtinArity (.stringElems bytes) 0 0 1 => bytes == #[195, 169]
  | _ => false

#guard failsWith "out='é'.elems(note(1), x=2)" fun
  | .builtinKeyword (.stringElems bytes) "x" => bytes == #[195, 169]
  | _ => false

#guard failsWith "out='é'.elems()[note(2)]" fun
  | .indexRange 2 2 => true
  | _ => false

#guard failsWith "out={'é'.elems():note(2)}" fun
  | .unhashableKey (.stringElems _) => true
  | _ => false

#guard failsWith "out=note('é')[0].upper()" fun
  | .missingAttribute (.rawString raw) "upper" => raw.bytes == #[195]
  | _ => false

#guard failsWith "out=list(*note('é'.elems()))" fun
  | .builtinArity .list 0 1 2 => true
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module
