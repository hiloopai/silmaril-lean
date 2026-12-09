module

import Silmaril.Languages.Starlark.Frontend.Module.Continuation.Nested.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Continuation.Nested.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module.Continuation.Nested.Checks

open Functions Functions.Continuation Modules

private def chain (leaf middle : String) : String :=
  "def leaf(x):\n" ++ leaf ++
  "def middle(x):\n    saved = " ++ middle ++ "\n    return saved\n" ++
  "def outer(x):\n    saved = middle(x)\n    return saved\n"

private def success := chain "    local = x\n    return local\n" "leaf(x)" ++
  "saved = 8\ncall = outer\na = call(23)\nout = saved\nb = outer(7)\n"

#guard match runUtf8 3 success.toUTF8, runUtf8 2 success.toUTF8 with
  | .ok (.done (.ok pub state)), .ok (.stopped .exhausted short) =>
    pub.exports.lookup "a" == some (.scalar (.int 23)) &&
      pub.exports.lookup "out" == some (.scalar (.int 8)) &&
      pub.exports.lookup "b" == some (.scalar (.int 7)) &&
      pub.exports.lookup "call" == pub.exports.lookup "outer" && short.heap.size < state.heap.size
  | _, _ => false

private def failed (bodyFault : Bool) : String :=
  chain (if bodyFault then "    broken = broken\n    return x\n" else "    return x\n")
    (if bodyFault then "leaf(x)" else "leaf()") ++ "prior = 17\nout = outer(23)\nafter = 42\n"

private def enterRequest (program : Program) (stack : CallDepth.Stack) (state : Lists.State)
    (request : Functions.Continuation.Nested.Request) : Option Suspended := do
  let .ok (fn, actual) reached := operands request.callee request.arg state | none
  let .done (.ok call) := suspendAt program stack request.target reached fn actual | none
  pure call

-- Read the suspended local slots against the final heap, not the snapshot
-- taken before the call. Neither frame's assignment may be written on fault.
private def pendingUntouched (bodyFault : Bool) : Bool := Id.run do
  let .ok ast := Module.parseUtf8 (failed bodyFault).toUTF8 | return false
  let .ok linked := Modules.Resolve.resolve ast.toCommands | return false
  let commands := linked.source.commands
  let start := Modules.enter linked.source {}
  let .done (.ok () caller) := Modules.Continuation.Nested.runCommands linked.program 3 (commands.take 4) start |
    return false
  let some (Modules.Command.exec code) := commands[4]? | return false
  let some root := Functions.Continuation.Nested.request? code.body | return false
  let some outer := enterRequest linked.program rootStack caller root | return false
  let .seq first _ := outer.body | return false
  let some inner := Functions.Continuation.Nested.request? first | return false
  let some middle := enterRequest linked.program outer.stack outer.active inner | return false
  let .done (.error (.runtime fault) reached) := Modules.Continuation.Nested.runCommands linked.program 3 commands start |
    return false
  let rightFault := match fault with
    | .namedMissingArguments "leaf" ["x"] => !bodyFault
    | .uninitialized ⟨.local,"broken"⟩ => bodyFault
    | _ => false
  let pendingRead := fun (call : Suspended) =>
    let slot := fileSlot "saved"
    (call.active.slots slot).isSome && ((restoreCaller call.active reached).bindingValue slot).toOption.isNone
  return rightFault && outer.stack.size == 2 && middle.stack.size == 3 &&
    pendingRead outer && pendingRead middle &&
    (reached.bindingValue (globalSlot "out")).toOption.isNone &&
    (reached.bindingValue (globalSlot "after")).toOption.isNone &&
    (reached.bindingValue (globalSlot "prior")).toOption == some (.scalar (.int 17))

#guard pendingUntouched false && pendingUntouched true

#guard match runUtf8 2 "def spin(x):\n    saved = spin(x)\n    return saved\nout = spin(23)\n".toUTF8 with
  | .ok (.stopped (.entry (.reentry (.function 0))) _) => true
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.Continuation.Nested.Checks
