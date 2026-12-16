module

import all Silmaril.Prelude.ValueFamily.CUnion.Defs
import all Silmaril.Prelude.ValueFamily.CUnion.Layout
import all Silmaril.Prelude.ValueFamily.CUnion.Bundle
import all Silmaril.Prelude.ValueFamily.CUnion.Reflect
import all Silmaril.Prelude.ValueFamily.CUnion.Thms
import all Silmaril.Prelude.ValueFamily.CUnion.Examples
import all Silmaril.Prelude.ValueFamily.CUnion.Grouped
import all Silmaril.Prelude.ValueFamily.CUnion.Enum
import all Silmaril.Prelude.ValueFamily.CUnion.EnumExamples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Audit the entire family-indexed C union topic, including the private declarations. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let root := `Silmaril.Prelude.ValueFamily.CUnion
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless root.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} transitively uses {ax}"
    count := count + 1
  if count == 0 then throwError "No declarations found in {root}"
  logInfo m!"Audited {count} declarations in {root}"
