module

public import Silmaril.Languages.Starlark.Functions.Lowering.Resolve.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.PrintNative

open Silmaril.Languages.Starlark
open Lists Functions.Lowering.Resolve

theorem resolve_print (context : Context) : resolveReadValue context "print" =
    (if "print" ∈ context.locals then .ok (.atom (.read (.bound ⟨.local, "print"⟩)), some ⟨.local, "print"⟩)
    else if "print" ∈ context.globals then .ok (.atom (.read (.bound ⟨.global, "print"⟩)), some ⟨.global, "print"⟩)
    else if context.profile.print then .ok (.atom (.builtin .print), none)
    else .error (.lexical (.undefinedName "print"))) := by
  have absent : HostBuiltin.resolve context.profile.host "print" = none := by
    cases found : HostBuiltin.resolve context.profile.host "print" with
    | none => rfl
    | some id =>
      have named := HostBuiltin.resolve_name found
      cases id <;> simp [HostBuiltin.sourceName] at named
      rename_i kind
      cases kind <;> simp [HostObjectKind.name] at named
  have notDefault : Builtin.resolve "print" = none := rfl
  by_cases localName : "print" ∈ context.locals <;> by_cases globalName : "print" ∈ context.globals <;>
    cases hp : context.profile.print <;>
    simp [resolveReadValue, Silmaril.Languages.Starlark.resolveName, localName, globalName, absent, notDefault, hp]

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.PrintNative
