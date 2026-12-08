module

import Silmaril.Languages.Starlark.Frontend.Module.Continuation.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Continuation.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module.Continuation.Checks

open Functions Functions.Continuation Modules

private def returned :=
  "def f(x):\n    local = x\n    return local\nlocal = 8\ncall = f\na = call(23)\nout = local\nb = f(7)\n"

-- Calls through the original closure and its alias, with fresh locals and
-- resumed caller bindings at the next command, publish through the usual path.
#guard match runUtf8 returned.toUTF8 with
  | .ok (.done (.ok pub state)) =>
    pub.exports.lookup "a" == some (.scalar (.int 23)) &&
      pub.exports.lookup "out" == some (.scalar (.int 8)) &&
      pub.exports.lookup "b" == some (.scalar (.int 7)) &&
      pub.exports.lookup "call" == pub.exports.lookup "f" && state.iterators.isEmpty
  | _ => false

private def showsSuspension : Bool := Id.run do
  let .ok parsed := Module.parseUtf8 returned.toUTF8 | return false
  let .ok linked := Modules.Resolve.resolve parsed.toCommands | return false
  let .done (.ok () caller) := Modules.Continuation.runCommands linked.program (linked.source.commands.take 3)
    (Modules.enter linked.source {}) | return false
  let some (Modules.Command.exec command) := linked.source.commands[3]? | return false
  let .assignExpr target (.call (.atom callee) [.atom arg] [] none none) := command.body | return false
  let .ok (fn, actual) reached := operands callee (some arg) caller | return false
  let .done (.ok suspended) := suspend linked.program target reached fn actual | return false
  let .done (.ok .next resumed) := runSuspended linked.program suspended | return false
  return suspended.stack.size == 2 &&
    (suspended.caller.bindingValue target).toOption.isNone &&
    (suspended.active.bindingValue (fileSlot "x")).toOption == some (.scalar (.int 23)) &&
    (resumed.bindingValue target).toOption == some (.scalar (.int 23)) &&
    (resumed.bindingValue (globalSlot "local")).toOption == some (.scalar (.int 8))

#guard showsSuspension

private def missing := "def f(x):\n    return x\na = 8\nb = f()\nc = 42\n"
private def inBody := "def f(x):\n    local = local\n    return x\na = 8\nb = f(30)\nc = 42\n"

-- Binder and body failures are actual language faults, not unsupported and
-- not overflow. Binding fails before reserving argument/local slots.
#guard match runUtf8 missing.toUTF8, runUtf8 inBody.toUTF8 with
  | .ok (.done (.error (.runtime (.namedMissingArguments "f" ["x"])) bindState)),
    .ok (.done (.error (.runtime (.uninitialized ⟨.local, "local"⟩)) bodyState)) =>
      bindState.heap.size == 5 && bodyState.heap.size == 7 &&
        (bindState.bindingValue (globalSlot "a")).toOption.isNone &&
        (bodyState.bindingValue (globalSlot "a")).toOption.isNone
  | _, _ => false

-- This is a language-success control outside the admitted driver, not a fake
-- completion or an overflow. There is no fallback to the recursive evaluator.
#guard match runUtf8 "def f(x):\n    return x\ndef g(x):\n    return f(x)\na = g(1)\n".toUTF8 with
  | .ok (.unsupported _) => true
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.Continuation.Checks
