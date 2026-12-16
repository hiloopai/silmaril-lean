module

import all Silmaril.Prelude.CReflect.Defs
import all Silmaril.Prelude.CReflect.Geometry
import all Silmaril.Prelude.CReflect.Typed
import all Silmaril.Prelude.CReflect.Projection
import all Silmaril.Prelude.CReflect.Thms
import all Silmaril.Prelude.CReflect.Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Prelude.CReflect).isPrefixOf owner ||
        (`Silmaril.Proofs.Prelude.CReflect).isPrefixOf owner do continue
    seen := seen.insert owner
    count := count + 1
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} transitively uses {ax}"
      used := used.insert ax
  for owner in [`Silmaril.Prelude.CReflect.Defs, `Silmaril.Prelude.CReflect.Geometry,
      `Silmaril.Prelude.CReflect.Typed, `Silmaril.Prelude.CReflect.Projection,
      `Silmaril.Prelude.CReflect.Thms, `Silmaril.Prelude.CReflect.Examples,
      `Silmaril.Proofs.Prelude.CReflect.Projection] do
    unless seen.contains owner do throwError "Missing declarations from {owner}"
  logInfo m!"Checked {count} C reflection declarations, using {used.toList}"
