module

import all Silmaril.Dwarf.Location.Tests
import all Silmaril.Dwarf.Location.SectionTests
import all Silmaril.Dwarf.Location.Thms
import all Silmaril.Dwarf.Location.ByteLists.Thms
import all Silmaril.Dwarf.Location.RangeLists.Thms
import all Silmaril.Dwarf.Location.GnuViews.Thms
import all Silmaril.Dwarf.Location.GnuViews.Tests
import all Silmaril.Dwarf.Location.GnuClient.Thms
import all Silmaril.Dwarf.Location.GnuClient.Tests
import all Silmaril.Dwarf.Location.RangeLists.Tests
import all Silmaril.Dwarf.Location.Control.Thms
import all Silmaril.Dwarf.Location.Pieces.Thms
import all Silmaril.Dwarf.Location.Pieces.Tests
import all Silmaril.Wasm.Tools.Dwarf.Location.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! # Audit the location API, proof modules and range adapter -/

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  for topic in [`Silmaril.Dwarf.Location, `Silmaril.Proofs.Dwarf.Location,
      `Silmaril.Wasm.Tools.Dwarf.Location] do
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
