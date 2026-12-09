module

import Lake
import Lake.Load.Workspace

open Lake Lean

public def main (args : List String) : IO Unit := do
  let [target] := args | throw <| IO.userError "expected a single Life module name"
  let (elan?, some lean, some lake) ← Lake.findInstall?
    | throw <| IO.userError "could not locate the Lean and Lake toolchain"
  let .ok lakeEnv ← (Lake.Env.compute lake lean elan? true).toBaseIO
    | throw <| IO.userError "could not configure Lake without the cache"
  let (ws?, log) ← (Lake.loadWorkspace {lakeEnv, wsDir := ← IO.currentDir}).captureLog
  for entry in log.entries do
    if entry.level ≥ .warning then
      throw <| IO.userError entry.toString
  let some ws := ws? | throw <| IO.userError "could not load the Life workspace"
  let some root := ws.findTargetModule? target.toName
    | throw <| IO.userError s!"could not resolve the Life target {target}"
  let imports ← ws.runBuild root.transImports.fetch {noBuild := true, failLv := .warning}
  -- The graph follows one provider per name while the build checks all
  -- providers. The first divergence must be a name already in this graph.
  for mod in imports.push root do
    let providers := ws.findModules mod.name
    let #[provider] := providers
      | throw <| IO.userError s!"{mod.name} has {providers.size} workspace providers"
    unless provider.pkg.wsIdx == mod.pkg.wsIdx && provider.lib.name == mod.lib.name do
      throw <| IO.userError s!"inconsistent workspace provider for {mod.name}"
  IO.println (toJson imports).compress
