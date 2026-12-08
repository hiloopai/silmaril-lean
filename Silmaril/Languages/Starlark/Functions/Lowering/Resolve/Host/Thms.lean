module

public import Silmaril.Languages.Starlark.Functions.Lowering.Resolve.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Lowering.Resolve.Host.ModuleObject

public section

namespace Silmaril.Languages.Starlark.Functions.Lowering.Resolve

/-- A supplied capability resolves to a callable constant with no capture
input, only after the normal lexical resolver left the name unbound. -/
theorem resolveRead_supplied (context : Context) (name : String) (id : Lists.HostBuiltin)
    (legal : name.toList.head? ≠ some '$')
    (unbound : Starlark.resolveName context.locals context.globals name = .error (.undefinedName name))
    (installed : Lists.HostBuiltin.resolve context.profile.host name = some id) :
    resolveReadValue context name = .ok (.atom (.builtin (.host id)), none) := by
  simp [resolveReadValue, legal, unbound, installed]

/-- A lexical binding wins even if the caller installed a same-named capability. -/
theorem resolveRead_shadow (context : Context) (name : String) (slot : Binding)
    (legal : name.toList.head? ≠ some '$')
    (bound : Starlark.resolveName context.locals context.globals name = .ok (.bound slot)) :
    resolveReadValue context name = .ok (.atom (.read (.bound slot)), some slot) := by
  simp [resolveReadValue, legal, bound]

/-- A successful capability lookup recovers an entry in the caller's finite supply. -/
theorem hostLookup_mem {profile : Profile} {name : String} {id : Lists.HostBuiltin}
    (found : Lists.HostBuiltin.resolve profile.host name = some id) : id ∈ profile.host :=
  List.mem_of_find?_eq_some found

/-- No profile lacking the reporter can resolve an otherwise unbound
`error`. A producer's profile or the presence of a runtime sink is irrelevant. -/
theorem resolveRead_noReporter (context : Context)
    (unbound : Starlark.resolveName context.locals context.globals "error" = .error (.undefinedName "error"))
    (absent : .report ∉ context.profile.host) :
    resolveReadValue context "error" = .error (.lexical (.undefinedName "error")) := by
  have noHost : Lists.HostBuiltin.resolve context.profile.host "error" = none := by
    cases found : Lists.HostBuiltin.resolve context.profile.host "error" with
    | none => rfl
    | some id =>
      have name := Lists.HostBuiltin.resolve_name found
      cases id with
      | makeObject kind => cases kind <;> simp [Lists.HostBuiltin.sourceName, Lists.HostObjectKind.name] at name
      | floatEq | catchError | «matches» | freeze | makeModule => simp [Lists.HostBuiltin.sourceName] at name
      | report => exact (absent (hostLookup_mem found)).elim
  have regular : Lists.Builtin.resolve "error" = none := rfl
  have notSet : ("error" == "set") = false := rfl
  simp [resolveReadValue, unbound, noHost, notSet, regular]

/-- `matches` is neither a standard builtin nor inherited from another source entry. -/
theorem resolveRead_noMatches (context : Context)
    (unbound : Starlark.resolveName context.locals context.globals "matches" = .error (.undefinedName "matches"))
    (absent : .matches ∉ context.profile.host) :
    resolveReadValue context "matches" = .error (.lexical (.undefinedName "matches")) := by
  have noHost : Lists.HostBuiltin.resolve context.profile.host "matches" = none := by
    cases found : Lists.HostBuiltin.resolve context.profile.host "matches" with
    | none => rfl
    | some id =>
      have name := Lists.HostBuiltin.resolve_name found
      cases id with
      | makeObject kind => cases kind <;> simp [Lists.HostBuiltin.sourceName, Lists.HostObjectKind.name] at name
      | floatEq | report | catchError | freeze | makeModule => simp [Lists.HostBuiltin.sourceName] at name
      | «matches» => exact (absent (hostLookup_mem found)).elim
  have regular : Lists.Builtin.resolve "matches" = none := rfl
  have notSet : ("matches" == "set") = false := rfl
  simp [resolveReadValue, unbound, noHost, notSet, regular]

/-- `_freeze` is only available in the finite profile of the source entry. -/
theorem resolveRead_noFreeze (context : Context)
    (unbound : Starlark.resolveName context.locals context.globals "_freeze" = .error (.undefinedName "_freeze"))
    (absent : .freeze ∉ context.profile.host) :
    resolveReadValue context "_freeze" = .error (.lexical (.undefinedName "_freeze")) := by
  have noHost : Lists.HostBuiltin.resolve context.profile.host "_freeze" = none := by
    cases found : Lists.HostBuiltin.resolve context.profile.host "_freeze" with
    | none => rfl
    | some id =>
      have name := Lists.HostBuiltin.resolve_name found
      cases id with
      | freeze => exact (absent (hostLookup_mem found)).elim
      | makeObject kind => cases kind <;> simp [Lists.HostBuiltin.sourceName, Lists.HostObjectKind.name] at name
      | _ => simp [Lists.HostBuiltin.sourceName] at name
  have regular : Lists.Builtin.resolve "_freeze" = none := rfl
  have notSet : ("_freeze" == "set") = false := rfl
  simp [resolveReadValue, unbound, noHost, notSet, regular]

/-- The module constructor does not come from the builtin table or a loaded value. -/
theorem resolveRead_noModuleObject (context : Context)
    (unbound : Starlark.resolveName context.locals context.globals "module" = .error (.undefinedName "module"))
    (absent : .makeModule ∉ context.profile.host) :
    resolveReadValue context "module" = .error (.lexical (.undefinedName "module")) :=
  Proofs.Languages.Starlark.Functions.Lowering.Resolve.resolveRead_noModuleObject context unbound absent

end Silmaril.Languages.Starlark.Functions.Lowering.Resolve
