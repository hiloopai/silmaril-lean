module

import all Silmaril.Prelude.ValueFamily.Defs
import all Silmaril.Prelude.ValueFamily.Metadata
import all Silmaril.Prelude.ValueFamily.Thms
import all Silmaril.Prelude.ValueFamily.Transport
import all Silmaril.Prelude.ValueFamily.Slots
import all Silmaril.Prelude.ValueFamily.Layout
import all Silmaril.Prelude.ValueFamily.Examples
import all Silmaril.Prelude.ValueFamily.DescriptorExamples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owners := [`Silmaril.Prelude.ValueFamily.Defs, `Silmaril.Prelude.ValueFamily.Metadata,
    `Silmaril.Prelude.ValueFamily.Thms, `Silmaril.Prelude.ValueFamily.Transport,
    `Silmaril.Prelude.ValueFamily.Slots, `Silmaril.Prelude.ValueFamily.Layout,
    `Silmaril.Prelude.ValueFamily.Examples, `Silmaril.Prelude.ValueFamily.DescriptorExamples]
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
  logInfo m!"Checked {count} value family declarations, using {used.toList}"
