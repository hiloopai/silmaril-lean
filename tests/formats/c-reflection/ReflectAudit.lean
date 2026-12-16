module

import all ReflectFixture
import all ReflectImports
import all ReflectFormats
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for owner in [`ReflectFixture, `ReflectImports, `ReflectFormats] do
    let mut checked : Nat := 0
    for (name, _) in env.constants do
      let some idx := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[idx.toNat]! == owner do continue
      for ax in ← collectAxioms name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{name} transitively uses {ax}"
      checked := checked + 1
    if checked == 0 then throwError "no declarations found in {owner}"
    logInfo m!"{owner}: audited {checked} declarations"
