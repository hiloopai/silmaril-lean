module

import all Silmaril.Dwarf.Location.Control.Tests
import all Silmaril.Dwarf.Location.Control.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! # Audit bounded DWARF expressions, proofs and clients -/

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  for topic in [`Silmaril.Dwarf.Location.Control, `Silmaril.Proofs.Dwarf.Location.Control] do
    let mut count : Nat := 0
    for (name, _) in env.constants do
      let some idx := env.getModuleIdxFor? name | continue
      unless topic.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
      count := count + 1
      for ax in ← collectAxioms name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
    if count == 0 then throwError "No declarations found for {topic}"
    logInfo m!"Checked {count} declarations in {topic}"
