module

public import Silmaril.Languages.Starlark.Modules.Resolve.Defs
public import Silmaril.Languages.Starlark.Modules.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Modules.Resolve

/-- Profile-aware checked elaboration followed by the independent resolved module rules. -/
inductive InitializesWith (profile : Functions.Lowering.Resolve.Profile) (commands : List Command)
    (host : Catalog) (caller : Lists.State) (linked : Functions.Program) : Result → Prop where
  | reject {error : Error} : resolve commands linked profile = .error error →
      InitializesWith profile commands host caller linked (.error error)
  | run {resolved : ResolvedModule} {out : Modules.Result Published} :
      resolve commands linked profile = .ok resolved →
      Modules.Initializes resolved.program host resolved.source caller out →
      InitializesWith profile commands host caller linked (.ok out)

abbrev Initializes := InitializesWith {}

end Silmaril.Languages.Starlark.Modules.Resolve
