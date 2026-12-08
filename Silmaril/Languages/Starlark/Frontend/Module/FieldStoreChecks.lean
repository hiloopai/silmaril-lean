module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.FieldStoreChecks

open Functions Modules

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

private def placed (source : String) := parseUtf8WithFieldStores profile source.toUTF8

private def run (source : String) : Except IntakeError (Modules.Result Published) := do
  let parsed ← (placed source).mapError .frontend
  (parsed.run { print := true }).mapError .validation

#guard match placed "def f(x):\n\tx.field = rhs()\n" with
  | .ok ⟨[⟨_, .define "f" _ (.setField site), _⟩]⟩ =>
    site.site.dot.start.line == 2 && site.site.dot.start.byte == 12 && site.site.name == "field"
  | _ => false

#guard match run "missing().field = rhs()\n" with
  | .error (.validation (.expression (.lexical (.undefinedName "rhs")))) => true
  | _ => false

#guard match run "missing().field = len([])\n" with
  | .error (.validation (.expression (.lexical (.undefinedName "missing")))) => true
  | _ => false

-- The enclosing function stays out of execution even though the store sits
-- in an uncalled child and its RHS refers to both an outer local and a global.
#guard match run "global_value = 2\ndef outer(obj):\n  def inner():\n    obj.undeclared_field = [obj, global_value]\n  return inner\nprint('never reached')\n" with
  | .error (.validation (.unsupportedFieldStore site)) =>
    site.name == "undeclared_field" && site.dot.start.line == 4
  | _ => false

-- Neither source execution nor load dispatch is reached before refusal.
#guard match run "load('absent.star', 'obj')\nprint('never reached')\nobj.field = len([])\n" with
  | .error (.validation (.unsupportedFieldStore site)) => site.name == "field" && site.dot.start.line == 3
  | _ => false

#guard match run "field.field = 1\n" with
  | .error (.validation (.expression (.lexical (.undefinedName "field")))) => true
  | _ => false

#guard match placed "load('dep.star', 'right')\nleft = 1\nleft.field = right\n" with
  | .ok parsed => match parsed.toCommands with
    | [_, _, .setField assignment] =>
      let block := Resolve.moduleBlock parsed.toCommands
      match Resolve.elaborateFieldAssignment block.reads assignment #[] with
      | .ok (checked, linked) =>
        linked.isEmpty && checked.assignment.site == assignment.site &&
        checked.reads == [fileSlot "right", globalSlot "left"] && Resolve.globalNames parsed.toCommands == ["left"]
      | _ => false
    | _ => false
  | _ => false

#guard match placed "get().field = rhs()\n" with
  | .ok ⟨[⟨span, .setField assignment, [receiverCall, rhsCall]⟩]⟩ =>
    assignment.site.statement == span && assignment.site.field.start.byte == 6 &&
    assignment.site.receiver == receiverCall.span && assignment.site.rhs == rhsCall.span
  | _ => false

-- A declaration from the RHS is linked before the receiver's declaration.
-- Exactly two declarations are returned by the lexical probe, not installed
-- by the command compiler, which refuses the site.
#guard match placed "(lambda: 1).field = lambda: 2\n" with
  | .ok parsed => match parsed.toCommands with
    | [.setField assignment] =>
      let block := Resolve.moduleBlock parsed.toCommands
      match Resolve.elaborateFieldAssignment block.reads assignment #[],
          Resolve.resolve parsed.toCommands with
      | .ok (⟨⟨_, .closure 0, .closure 1⟩, []⟩, linked), .error (.unsupportedFieldStore _) => linked.size == 2
      | _, _ => false
    | _ => false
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
