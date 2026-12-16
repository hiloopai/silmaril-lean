module

import all Silmaril.Prelude.Pointer.Examples
import all Silmaril.Machine.VirtualAddress.Pointer.TypedExamples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom ceiling for typed pointers and their proofs. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let topics := [`Silmaril.Prelude.Pointer, `Silmaril.Machine.VirtualAddress.Pointer.Typed,
    `Silmaril.Machine.VirtualAddress.Pointer.TypedRepresentation,
    `Silmaril.Machine.VirtualAddress.Pointer.TypedExamples]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless topics.any (·.isPrefixOf owner) do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No typed pointer declarations found"
  logInfo m!"Checked transitive axioms of {checked} typed pointer declarations"
