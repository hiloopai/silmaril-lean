module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Lists
open Modules (globalSlot)
open Functions.Builtins (stringRenderQuery)

private def zone : String := String.singleton (Char.ofNat 0x200B)

private def success : String := "zone = '" ++ zone ++ "'\n" ++ r#"
repr_alias = repr
str_alias = str
lead, tail = "é".elems()
raw = "".join([tail, "A", lead, tail, "�", lead])
quoted = repr_alias(*[raw], **{})
copied = str_alias(*[raw])
unicode = repr("é�")
plain = str("é�")
none_text = repr(None)
true_text = str(True)
false_text = repr(False)
big = repr(-123456789012345678901234567890)
num = str(29)
repr_type = type(quoted)
str_type = type(copied)
at_cap = repr("aa" + zone*10922)
plain_at_cap = str("a"*65536)

def shadow(repr, str, saved=repr):
    return [repr("x"), str(None), saved("x")]

scoped = shadow("local repr {}".format, "local str {}".format)
"#

private def moduleShadow : String := r#"
def repr(value):
    return "module repr {}".format(value)

def str(value):
    return "module str {}".format(value)

result = repr(2)
other = str("é")
"#

private def setup : String := r#"
events = []
def note(tag, value):
    events.append(tag)
    return value
saved_repr = repr
saved_str = str
"#

private def faultCall (expression : String) : String := setup ++ "out = " ++ expression ++ "\n"

private def tooLarge : String :=
  setup ++ "zone = '" ++ zone ++ "'\nout = saved_repr(note(1, zone*10923))\n"

private def cyclic : String := setup ++ r#"
cycle = []
cycle.append(cycle)
out = saved_repr(note(1, cycle))
"#

private def floatCase : String := faultCall "saved_str(note(1, 1.25))"

private def faults : List (String × String × List Int × Error) :=
  [("repr_missing", faultCall "saved_repr()", [], .builtinArity (.stringRender .repr) 1 1 0),
   ("str_missing", faultCall "saved_str()", [], .builtinArity (.stringRender .str) 1 1 0),
   ("repr_extra", faultCall "saved_repr(note(1, []), *note(2, [False]))",
      [1, 2], .builtinArity (.stringRender .repr) 1 1 2),
   ("str_extra", faultCall "saved_str(note(1, []), note(2, False))",
      [1, 2], .builtinArity (.stringRender .str) 1 1 2),
   ("repr_keyword", faultCall "saved_repr(note(1, []), note(2, 0), x=note(3, None))",
      [1, 2, 3], .builtinKeyword (.stringRender .repr) "x"),
   ("str_keyword", faultCall "saved_str(**note(1, {'x': 0}))",
      [1], .builtinKeyword (.stringRender .str) "x"),
   ("bad_spread", faultCall "saved_repr(x=note(1, 0), *note(2, 9), **note(3, {1: 0}))",
      [1, 2, 3], .keywordMustBeString (.scalar (.int 1))),
   ("oversize", tooLarge, [1], .sequenceSizeLimit 65540)]

public def stringRenderFixtures : List (String × String) :=
  [("success", success), ("module_shadow", moduleShadow), ("cyclic", cyclic), ("float", floatCase)] ++
    faults.map fun (name, source, _, _) => (name, source)

#guard match runUtf8 success.toUTF8 with
  | .ok (.ok published state) =>
    let get (name : String) := published.exports.lookup name
    let expectedCap := "\"aa" ++ String.join (List.replicate 10922 r#"\u200b"#) ++ "\""
    let bytes : Array UInt8 := #[169, 65, 195, 169, 239, 191, 189, 195]
    let localResults := [.string "local repr x", .string "local str None", .string r#""x""#]
    [("quoted", r#""\xa9Aé�\xc3""#), ("unicode", r#""é�""#), ("plain", "é�"),
      ("none_text", "None"), ("true_text", "True"), ("false_text", "False"), ("num", "29"),
      ("big", "-123456789012345678901234567890"), ("repr_type", "string"), ("str_type", "string"),
      ("at_cap", expectedCap), ("plain_at_cap", String.ofList (List.replicate 65536 'a'))].all
        (fun (name, text) => get name == some (.string text)) &&
      get "copied" == some (Lists.Value.ofStringBytes bytes) &&
      match get "scoped" with
      | some (.list address) =>
        match listElements address state with
        | .ok result _ => result == localResults
        | _ => false
      | _ => false
  | _ => false

#guard match runUtf8 moduleShadow.toUTF8 with
  | .ok (.ok published _) =>
    published.exports.lookup "result" == some (.string "module repr 2") &&
      published.exports.lookup "other" == some (.string "module str é")
  | _ => false

private def checkFailure (source : String) (trace : List Int) (check : Error → State → Bool) : Bool := Id.run do
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let .ok (.list addr) := frame.bindingValue (globalSlot "events") | return false
  let some ⟨.list effects, false⟩ := frame.heap[addr]? | return false
  return reached.iterators == caller.iterators && effects == trace.map (fun n => .scalar (.int n)) &&
    (frame.bindingValue (globalSlot "out")).toOption.isNone && check error frame

#guard faults.all fun (_, source, trace, expected) => checkFailure source trace fun error _ => error == expected

#guard checkFailure cyclic [1] fun error frame =>
  match error with
  | .renderListCycle address =>
    match frame.heap[address]? with
    | some ⟨.list [.list member], false⟩ => member == address
    | _ => false
  | _ => false

#guard match runUtf8 floatCase.toUTF8 with
  | .ok (.ok published reached) =>
    published.exports.lookup "out" == some (.string "1.25") &&
      match published.exports.lookup "events" with
      | some (.list address) =>
        match reached.heap[address]? with
        | some ⟨.list effects, true⟩ => effects == [.scalar (.int 1)]
        | _ => false
      | _ => false
  | _ => false

-- Host-provided string larger than normal checked construction allows.
#guard let large := Lists.Value.ofStringBytes (Array.replicate 65536 65 ++ #[195])
       (stringRenderQuery .str large).toOption == some large

end Silmaril.Languages.Starlark.Frontend.Module
