module

import all Silmaril.Formats.Compression.Gzip.Wire.Defs
import all Silmaril.Formats.Compression.Gzip.Wire.Thms
import all Silmaril.Formats.Compression.Gzip.Wire.Examples
import all Silmaril.Formats.Zip.Records
import all Silmaril.Formats.Zip.Extra
import all Silmaril.Formats.Zip.Defs
import all Silmaril.Formats.Zip.Thms
import all Silmaril.Formats.Zip.Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let roots := [`Silmaril.Formats.Compression.Gzip.Wire, `Silmaril.Formats.Zip]
  let roots := if env.header.moduleNames.contains `ArchiveReflection then
      `ArchiveReflection :: roots else roots
  for root in roots do
    let mut count : Nat := 0
    let mut used := #[]
    for (name, _) in env.constants do
      let some idx := env.getModuleIdxFor? name | continue
      unless root.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "{name} depends on {ax}"
        unless used.contains ax do used := used.push ax
      count := count + 1
    if count == 0 then throwError "No declarations audited for {root}"
    logInfo m!"{root} uses {used} across {count} declarations"
