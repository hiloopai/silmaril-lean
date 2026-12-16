module

import all Silmaril.Prelude.PointerMeta.Bytes
import all Silmaril.Prelude.PointerMeta.Examples
import all Silmaril.Prelude.PointerMeta.FullThms
import all Silmaril.Prelude.PointerMeta.StoredExamples
import all Silmaril.Proofs.Prelude.PointerMeta.Paths
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Audit the public declarations, examples and their implementation proofs. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for root in [`Silmaril.Prelude.PointerMeta, `Silmaril.Proofs.Prelude.PointerMeta] do
    let mut count : Nat := 0
    for (name, _) in env.constants do
      let some idx := env.getModuleIdxFor? name | continue
      unless root.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "{name} transitively uses {ax}"
      count := count + 1
    if count == 0 then throwError "No declarations found in {root}"
    logInfo m!"Audited {count} declarations in {root}"
