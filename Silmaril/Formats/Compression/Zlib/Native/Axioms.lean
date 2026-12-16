module

import all Silmaril.Formats.Compression.Zlib.Native.Thms
import all Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let root := `Silmaril.Formats.Compression.Zlib.Native
  let mut count : Nat := 0
  let mut observed : Array Name := #[]
  for (name, _) in env.constants do
    let some i := env.getModuleIdxFor? name | continue
    unless root.isPrefixOf env.header.moduleNames[i.toNat]! do continue
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} uses {ax}"
      unless observed.contains ax do observed := observed.push ax
    count := count + 1
  if count == 0 then throwError "No native zlib declarations found"
  logInfo m!"Audited {count} native zlib declarations. Transitive axioms {observed}"
