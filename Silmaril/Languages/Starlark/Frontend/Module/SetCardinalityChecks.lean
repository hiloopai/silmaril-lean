module

import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module.SetCardinalityChecks

open Lists Functions Modules

private def run (source : String) (enabled : Bool) := do
  let parsed ← parseUtf8WithBareTupleValues ⟨.pinnedGo, .pinnedGo, true⟩ source.toUTF8
  pure (Resolve.runModule parsed.toCommands (fun _ => none)
    {setCardinality := enabled, boundSearchIdentity := true} #[] {set := true})

private def live : Bool := Id.run do
  let src := "card = len\ndef call(len, x):\n    return len(x)\nempty = card(set())\nmethods = set([\"\".count for x in range(18)])\ncount = call(card, methods)\ns = set([1, 1])\nalias = s\ns.update(set([2, 2]))\nupdated = card(alias)\n"
  let .ok (.ok (.ok pub state)) := run src true | return false
  let .ok (.ok (.error (.runtime (.builtinType .len (.set _))) _)) := run src false | return false
  let some (.set address) := pub.exports.lookup "s" | return false
  let .ok (_, true) := GoSet.Runtime.readCell state.heap address | return false
  let .ok size _ := Builtins.invoke .len ⟨[.set address], []⟩ state | return false
  return pub.exports.lookup "empty" == some (.scalar (.int 0)) &&
    pub.exports.lookup "count" == some (.scalar (.int 18)) &&
    pub.exports.lookup "updated" == some size && size == .scalar (.int 2)

private def guarded : Bool := Id.run do
  let state : State := {setCardinality := true, heap := #[⟨.list [], false⟩, ⟨.set [.scalar .none], true⟩], iterators := [1]}
  let .error (.wrongCellKind 0) _ := Builtins.invoke .len ⟨[.set 0], []⟩ state | return false
  let .error (.danglingAddress 2) _ := Builtins.invoke .len ⟨[.set 2], []⟩ state | return false
  let .error (.wrongCellKind 1) _ := Builtins.invoke .len ⟨[.list 1], []⟩ state | return false
  let .error (.builtinType .len (.set 2)) _ :=
    Builtins.invoke .len ⟨[.set 2], []⟩ {state with setCardinality := false} | return false
  let .error (.builtinKeyword .len "arg") _ := Builtins.invoke .len ⟨[.set 2], [("arg", .scalar .none)]⟩ state | return false
  let .error (.builtinArity .len 1 1 2) _ := Builtins.invoke .len ⟨[.set 2, .set 1], []⟩ state | return false
  let .error (.builtinType .list (.set 1)) _ := Builtins.invoke .list ⟨[.set 1], []⟩ state | return false
  let .ok (.scalar (.int 1)) same := Builtins.invoke .len ⟨[.set 1], []⟩ state | return false
  return same.heap == state.heap && same.iterators == state.iterators

#guard live
#guard guarded

end Silmaril.Languages.Starlark.Frontend.Module.SetCardinalityChecks
