module

import Length.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command

-- Audit both public headers, including future declarations, transitively.
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for mod in [`Length.Emitted, `Length.Thms] do
    let mut count := 0
    for (name, _) in env.constants do
      let some idx := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[idx.toNat]! == mod do continue
      let used ← collectAxioms name
      for ax in used do
        unless allowed.contains ax do throwError "{name} depends on {ax}"
      if (`GhidraReplay.Length).isPrefixOf name then
        logInfo m!"{name} depends on {used}"
        count := count + 1
    if count == 0 then throwError "No declarations audited in {mod}"
