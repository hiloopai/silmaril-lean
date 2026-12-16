module

import all Silmaril.Prelude.LibC.Examples
import all Silmaril.Prelude.LibC.Reflection.Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom ceiling for libc layouts and their proofs. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let topic := `Silmaril.Prelude.LibC
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless topic.isPrefixOf owner do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No libc layout declarations found"
  logInfo m!"Checked transitive axioms of {checked} libc layout declarations"
