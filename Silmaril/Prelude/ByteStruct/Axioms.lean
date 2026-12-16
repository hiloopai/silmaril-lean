module

import all Silmaril.Prelude.ByteStruct.Examples
import all Silmaril.Prelude.ByteStruct.PrivateImport
import all Silmaril.Prelude.ByteStruct.Reflection.Examples
import all Silmaril.Prelude.ByteStruct.Reflection.Distinct
import all Silmaril.Prelude.ByteStruct.Reflection.ValueExamples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Audit the bridge and generated declarations, including the field and C laws. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owners := [`Silmaril.Prelude.ByteStruct.Defs, `Silmaril.Prelude.ByteStruct.Thms,
    `Silmaril.Prelude.ByteStruct.Array.Defs,
    `Silmaril.Prelude.ByteStruct.Reflection.Defs, `Silmaril.Prelude.ByteStruct.Reflection.Examples,
    `Silmaril.Prelude.ByteStruct.Reflection.Distinct,
    `Silmaril.Prelude.ByteStruct.Reflection.Values, `Silmaril.Prelude.ByteStruct.Reflection.ValueExamples,
    `Silmaril.Prelude.ByteStruct.Examples, `Silmaril.Prelude.ByteStruct.PrivateImport]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless owners.contains env.header.moduleNames[idx.toNat]! do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No byte structure declarations found"
  logInfo m!"Checked transitive axioms of {checked} byte structure declarations"
