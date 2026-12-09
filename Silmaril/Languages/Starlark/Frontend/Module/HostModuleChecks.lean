module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.HostModuleChecks

open Lists Functions Modules

private def file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def capability : Lowering.Resolve.Profile := { host := [.makeModule] }

private def loadProbe : Bool :=
  let prod := "secret = 31\ndef f(x): return x + secret\ndef box(): return module(\"inner\", data = [8])\nshelf = module(\"sample\", z = None, f = f, a = box().data)\n"
  let client := "load(\"producer\", \"shelf\")\nsecret = 65\nout = shelf.f(6)\nalias = shelf\nsame = shelf == alias\nview = repr(alias)\n"
  match Loader.prepareConfigured file #[⟨⟨prod.toUTF8, []⟩, capability⟩,
      ⟨⟨client.toUTF8, [("producer", 0)]⟩, {}⟩] with
  | .ok graph =>
    match graph.load 1 with
    | .ok published reached =>
      match reached.cache.lookup 0 >>= (·.exports.lookup "shelf") with
      | some (.moduleObj address) =>
        (reached.runtime.heap.moduleAttrNames address).toOption == some ["a", "f", "z"] &&
        (match reached.runtime.heap.moduleAttr address "a" with
        | .ok (.list a) =>
          match appendAt a (.scalar (.int 9)) reached.runtime with
          | .error (.frozen b) _ => a == b
          | _ => false
        | _ => false) &&
        published.exports.lookup "alias" == some (.moduleObj address) &&
        published.exports.lookup "out" == some (.scalar (.int 37)) &&
        published.exports.lookup "same" == some (.scalar (.bool true)) &&
        published.exports.lookup "view" == some (.string "<module \"sample\">")
      | _ => false
    | _ => false
  | _ => false

private def explicitFreezeProbe : Bool :=
  let src := "items = [1]\nobj = module(\"sample\", z = items)\nobj.z.append(2)\nfreezeAlias = _freeze(obj)\nfreezeAlias.z.append(3)\n"
  match runUtf8WithQuotedDefaults file src.toUTF8 {host := [.makeModule, .freeze]} with
  | .ok (.error (.runtime (.frozenListAppend addr)) state) =>
    state.heap[addr]? == some ⟨.list [.scalar (.int 1), .scalar (.int 2)], true⟩
  | _ => false

private def noHostProbe : Bool :=
  match runUtf8WithQuotedDefaults file "out = module(\"x\")\n".toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "module")))) => true
  | _ => false

private def duplicateProbe : Bool :=
  let src := "m = module(\"lit\", a = 1, **{\"a\": 2})\nout = m.a\n"
  match runUtf8WithQuotedDefaults file src.toUTF8 capability with
  | .ok (.ok published _) => published.exports.lookup "out" == some (.scalar (.int 2))
  | _ => false

private def limitProbe : Bool :=
  let actual : Actual := ⟨[.string "m"], List.replicate 129 ("a", .scalar .none)⟩
  let seed := "untouched".toUTF8.data
  let caller : State := { heap := #[⟨.list [], false⟩], iterators := [0, 0], reports := some #[seed] }
  match Builtins.ModuleObject.call actual caller with
  | .error (.moduleMemberLimit 129) reached =>
    reached.heap == caller.heap && reached.iterators == caller.iterators && reached.reports == caller.reports
  | _ => false

#guard loadProbe
#guard explicitFreezeProbe
#guard noHostProbe
#guard duplicateProbe
#guard limitProbe

end Silmaril.Languages.Starlark.Frontend.Module.HostModuleChecks
