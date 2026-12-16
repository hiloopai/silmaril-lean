module

import all Silmaril.Prelude.ValueFamily.Index
import all Silmaril.Prelude.ValueFamily.IndexExamples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owners := [`Silmaril.Prelude.ValueFamily.Index, `Silmaril.Prelude.ValueFamily.IndexExamples]
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless owners.contains owner do continue
    seen := seen.insert owner
    count := count + 1
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} transitively uses {ax}"
      used := used.insert ax
  for owner in owners do
    unless seen.contains owner do throwError "Missing declarations from {owner}"
  logInfo m!"Checked {count} field indexing declarations, using {used.toList}"
