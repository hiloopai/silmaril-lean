module

import all Silmaril.Prelude.ValueFamily.CStruct.Examples
import all Silmaril.Prelude.ValueFamily.CStruct.Descriptors
import all Silmaril.Prelude.ValueFamily.CStruct.Index
import all Silmaril.Prelude.ValueFamily.CStruct.IndexExamples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! # Audit the family record and the shared provider modules -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let roots := #[`Silmaril.Prelude.ValueFamily.CStruct,
    `Silmaril.Prelude.ValueFamily.FieldLayouts, `Silmaril.Prelude.ValueFamily.FieldProviders]
  let mut counts := roots.map fun _ => 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    let some i := roots.findIdx? (·.isPrefixOf mod) | continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    counts := counts.modify i (· + 1)
  for root in roots, count in counts do
    if count == 0 then throwError "No declarations found in {root}"
    logInfo m!"Audited {count} declarations in {root}"
