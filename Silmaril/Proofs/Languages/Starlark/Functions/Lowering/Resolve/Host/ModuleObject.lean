module

public import Silmaril.Languages.Starlark.Functions.Lowering.Resolve.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Lowering.Resolve

open Silmaril.Languages.Starlark.Functions.Lowering.Resolve
open Silmaril.Languages.Starlark

theorem resolveRead_noModuleObject (context : Context)
    (unbound : Silmaril.Languages.Starlark.resolveName context.locals context.globals "module" = .error (.undefinedName "module"))
    (absent : .makeModule ∉ context.profile.host) :
    resolveReadValue context "module" = .error (.lexical (.undefinedName "module")) := by
  have noHost : Lists.HostBuiltin.resolve context.profile.host "module" = none := by
    cases found : Lists.HostBuiltin.resolve context.profile.host "module" with
    | none => rfl
    | some id =>
      have name := Lists.HostBuiltin.resolve_name found
      cases id with
      | makeModule => exact (absent (List.mem_of_find?_eq_some found)).elim
      | makeObject kind => cases kind <;> simp [Lists.HostBuiltin.sourceName, Lists.HostObjectKind.name] at name
      | _ => simp [Lists.HostBuiltin.sourceName] at name
  have regular : Lists.Builtin.resolve "module" = none := rfl
  have notSet : ("module" == "set") = false := rfl
  simp [resolveReadValue, unbound, noHost, notSet, regular]

end Silmaril.Proofs.Languages.Starlark.Functions.Lowering.Resolve
