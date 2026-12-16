module

import all Silmaril.Prelude.CUnion.Examples
import all Silmaril.Prelude.CUnion.Diagnostics
import all Silmaril.Prelude.CUnion.Reflection.Examples
import all Silmaril.Prelude.CUnion.Value.Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Audit the union geometry, tag proofs and generated declarations. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owners := [`Silmaril.Prelude.CUnion.Defs, `Silmaril.Prelude.CUnion.Thms,
    `Silmaril.Proofs.Prelude.CUnion.Tags, `Silmaril.Prelude.CUnion.Examples,
    `Silmaril.Prelude.CUnion.Diagnostics, `Silmaril.Prelude.CUnion.Reflection.Examples,
    `Silmaril.Prelude.CUnion.Value.Examples, `Silmaril.Prelude.CUnion.Tags,
    `Silmaril.Prelude.ValueFamily.StoredTags]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless owners.contains env.header.moduleNames[idx.toNat]! do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No C union declarations found"
  logInfo m!"Checked transitive axioms of {checked} C union declarations"
