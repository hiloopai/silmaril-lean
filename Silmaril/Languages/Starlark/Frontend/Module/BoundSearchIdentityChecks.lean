module

import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module.BoundSearchIdentityChecks

open Lists Functions Modules

private def run (source : String) (enabled : Bool) := do
  let parsed ← parseUtf8WithBareTupleValues ⟨.pinnedGo, .pinnedGo, true⟩ source.toUTF8
  pure (Resolve.runModule parsed.toCommands (fun _ => none)
    {boundSearchIdentity := enabled, callableRender := true, printTrace := some #[]} #[]
    {set := true, print := true})

private def identities : Bool := Id.run do
  let setup := "def recv():\n    print(\"receiver\")\n    return \"aba\"\na = recv().count\nalias = a\nb = recv().count\nc = \"zzz\".count\nd = \"aba\".find\ns = set([a, alias, b, 1, c, d])\n"
  let source := setup ++ "same = alias == a\nfresh = b == a\nin_alias = alias in s\nmiss = \"aba\".count in s\nx = a(\"a\")\ny = c(\"a\")\nz = d(\"b\")\nlabel = repr(a)\n"
  let .ok (.ok (.ok pub state)) := run source true | return false
  let .ok (.ok (.error (.runtime (.setKeyProfile (.builtin (.stringSearch .count "aba")))) off)) := run source false | return false
  let some (.set address) := pub.exports.lookup "s" | return false
  let .ok (members, true) := GoSet.Runtime.readCell state.heap address | return false
  let fields := ["a", "b", "c", "d"].map (fun name => pub.exports.lookup name)
  let [some a@(.builtin (.boundSearch ai .count _)), some b@(.builtin (.boundSearch bi .count _)),
    some c@(.builtin (.boundSearch ci .count _)), some d@(.builtin (.boundSearch di .find _))] := fields | return false
  return members == [a, b, .scalar (.int 1), c, d] && ai < bi && bi < ci && ci < di &&
    pub.exports.lookup "same" == some (.scalar (.bool true)) && pub.exports.lookup "fresh" == some (.scalar (.bool false)) &&
    pub.exports.lookup "in_alias" == some (.scalar (.bool true)) && pub.exports.lookup "miss" == some (.scalar (.bool false)) &&
    pub.exports.lookup "x" == some (.scalar (.int 2)) && pub.exports.lookup "y" == some (.scalar (.int 0)) &&
    pub.exports.lookup "z" == some (.scalar (.int 1)) &&
    pub.exports.lookup "label" == some (.string "<built-in method count of string value>") &&
    state.printTrace == some #["receiver".toUTF8.data, "receiver".toUTF8.data] && off.printTrace == state.printTrace

private def refusals : Bool := Id.run do
  let .ok (.ok (.error (.runtime (.setKeyProfile (.builtin (.stringSplit ..)))) state)) :=
    run "def mark(x):\n    print(x)\n    return \"\"\ns = set([mark(\"one\").count, mark(\"two\").split, mark(\"three\").find])\n" true | return false
  return state.printTrace == some #["one".toUTF8.data, "two".toUTF8.data, "three".toUTF8.data] &&
    !(state.heap.any fun cell => match cell.contents with | .set _ => true | _ => false)

#guard identities
#guard refusals
#guard ([StringSearch.count, .find, .rfind, .index, .rindex].map GoSet.Runtime.searchMethodHash) ==
  ([967952485, 3186659531, 3187857787, 151698490, 2901025770] : List UInt32)

end Silmaril.Languages.Starlark.Frontend.Module.BoundSearchIdentityChecks
