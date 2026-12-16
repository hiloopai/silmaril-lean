module

import all Silmaril.Courses.Cambridge.OptimisingCompilers.CheckedAnalysis
import all Silmaril.SSA.Analysis.Calls.Thms
import all Silmaril.SSA.Analysis.Memory.Tests
import all Silmaril.SSA.Analysis.FileSize.Thms
import all Silmaril.SSA.Analysis.FileSize.Tests
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Transitive assumption check for the Cambridge adapters, the shared analysis
and its SimpleProfiles clients on Neel Krishnaswami's typed SSA. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let topics := [`Silmaril.Courses.Cambridge.OptimisingCompilers.CheckedAnalysis,
    `Silmaril.SSA.Analysis, `Silmaril.Proofs.SSA.Analysis]
  for topic in topics do
    let mut count : Nat := 0
    for (name, _) in env.constants do
      let some idx := env.getModuleIdxFor? name | continue
      unless topic.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
      for ax in ← collectAxioms name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      count := count + 1
    if count == 0 then throwError "No declarations found for {topic}"
    logInfo m!"Checked {count} declarations in {topic}"
