module

import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module.CallableRenderChecks

open Lists Functions Modules

private def file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def enabled : State := {callableRender := true, printTrace := some #[]}

private def source := "def outer():\n    def real_name(): return 4\n    return real_name\nalias = outer()\nother = outer()\nfn = lambda: 7\nresult = repr([alias, (fn,), {\"k\": \"\".startswith}])\nvalue = alias() + other() + fn()\n"

private def returnsLabel (published : Published) (state : State) : Bool := Id.run do
  let some (.function one) := published.exports.lookup "alias" | return false
  let some (.function two) := published.exports.lookup "other" | return false
  let some (.function lam) := published.exports.lookup "fn" | return false
  let .error (.unknownDeclaration 2) := Builtins.CallableRender.render #[] state.heap .str (.function lam) |
    return false
  return one != two && state.callableRender && state.printTrace == some #[] &&
    published.exports.lookup "result" == some (.string "[<function real_name>, (<function lambda>,), {\"k\": <built-in method startswith of string value>}]") &&
    published.exports.lookup "value" == some (.scalar (.int 15))

private def standalone : Bool := Id.run do
  let .ok parsed := parseUtf8WithBareTupleValues file source.toUTF8 | return false
  let .ok (.ok published state) := Resolve.runModule parsed.toCommands (fun _ => none) enabled | return false
  let .ok (.error (.runtime (.builtinType (.stringRender .repr) (.function _))) _) :=
    Resolve.runModule parsed.toCommands (fun _ => none) {} | return false
  return returnsLabel published state

private def imported : Bool := Id.run do
  let producer := "def maker():\n    def first_name(): return 3\n    return first_name\nmade = maker()\n"
  let consumer := "load(\"producer\", local_alias=\"made\")\ntext = str(local_alias)\nvalue = local_alias()\n"
  let .ok graph := Loader.prepareUsing (parseUtf8WithBareTupleValues file)
    #[⟨producer.toUTF8, []⟩, ⟨consumer.toUTF8, [("producer", 0)]⟩] #[] | return false
  let cold : Modules.Loader.Session := {runtime := enabled}
  let .ok _ warm := graph.load 0 cold | return false
  return [cold, warm].all fun start =>
    match graph.load 1 start with
    | .ok published state => state.runtime.callableRender && state.cache.map Prod.fst == [1, 0] &&
      published.exports.lookup "text" == some (.string "<function first_name>") &&
      published.exports.lookup "value" == some (.scalar (.int 3))
    | .error .. => false

private def boundary : Bool := Id.run do
  let heap : Heap := #[⟨.function ⟨0, [], []⟩, false⟩]
  let unnamed : Program := #[{signature := {}, locals := [], free := [], body := .returnExpr (.atom (.scalar .none))}]
  let some (.error (.builtinType (.stringRender .str) (.function 0))) :=
    Builtins.CallableRender.label unnamed heap .str (.function 0) | return false
  let named := unnamed.map fun decl => {decl with sourceName := some (String.ofList (List.replicate 129 'a'))}
  let .error .renderWorkLimit := Builtins.CallableRender.render named heap .str (.function 0) | return false
  let .error (.rendering (.builtinType (.stringRender .repr) (.function 0))) :=
    Builtins.Print.prepare heap ⟨[.function 0], []⟩ | return false
  return true

#guard standalone
#guard imported
#guard boundary

end Silmaril.Languages.Starlark.Frontend.Module.CallableRenderChecks
