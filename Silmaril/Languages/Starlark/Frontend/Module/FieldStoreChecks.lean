module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.FieldStoreChecks

private def profile : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def ast (source : String) := parseFileUtf8WithFieldStores profile source.toUTF8

#guard match ast "get()[0].child. field = make(b'\\xff')\n" with
  | .ok [⟨span, .setField ⟨.scalarOp _ (.select (.unbound "child")) [.index _ receiver key], dot, field⟩
      (.call rhs _ args)⟩] =>
    span.start.byte == 0 && span.stop.byte == 37 && dot.start.byte == 14 && dot.stop.byte == 15 &&
      field.text == "field" && field.span.start.byte == 16 && field.span.stop.byte == 21 &&
      receiver.span.stop.byte == 5 && key.span.start.byte == 6 && rhs.start.byte == 24 &&
      (match args.positional with | [.bytes _ bs] => bs == #[255] | _ => false)
  | _ => false

#guard match ast "def f(x): x.append = rhs()\n" with
  | .ok [⟨_, .define ⟨_, _, _, [⟨_, .setField target (.call ..)⟩], _, _⟩⟩] =>
    target.field.text == "append" && target.dot.start.byte == 11
  | _ => false

#guard match parseUtf8WithFieldStores profile "def f(x):\n\tx.field = rhs()\n".toUTF8 with
  | .error ⟨.unsupported .fieldStore, dot⟩ => dot.start.line == 2 && dot.start.byte == 12
  | _ => false

#guard match parseUtf8WithFieldStores profile "missing().field = rhs()\n".toUTF8 with
  | .error ⟨.unsupported .fieldStore, dot⟩ => dot.start.byte == 9
  | _ => false

#guard match parseFileUtf8WithProfile profile "x.field = rhs()\n".toUTF8 with
  | .error _ => true
  | _ => false

#guard (["a.field += 1\n", "a.field, x = rhs()\n", "(a.field) = rhs()\n", "-a.field = rhs()\n",
    "a.field() = rhs()\n", "a. = rhs()\n", "a.field =\n"]).all fun source =>
    match ast source with | .error _ => true | _ => false

#guard match ast "a.field[0] = rhs()\n" with
  | .ok [⟨_, .setIndex (.scalarOp _ (.select (.unbound "field")) [_]) _ _⟩] => true
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.FieldStoreChecks
