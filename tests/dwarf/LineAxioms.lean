module

import all Silmaril.Dwarf.Line.Checks
import all Silmaril.Dwarf.Line.Thms
import all Silmaril.Wasm.Tools.Dwarf.Line.Checked.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  for topic in [`Silmaril.Dwarf.Line, `Silmaril.Proofs.Dwarf.Line, `Silmaril.Wasm.Tools.Dwarf.Line.Checked] do
    let mut count : Nat := 0
    for (name, _) in env.constants do
      let some i := env.getModuleIdxFor? name | continue
      unless topic.isPrefixOf env.header.moduleNames[i.toNat]! do continue
      for ax in ← collectAxioms name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      count := count + 1
    if count == 0 then throwError "No declarations found for {topic}"
    logInfo m!"Checked {count} declarations in {topic}"
