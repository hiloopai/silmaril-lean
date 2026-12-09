module

import all Silmaril.Semantics.MaurerMachine
import all Silmaril.Semantics.MaurerMachine.Defs
import all Silmaril.Semantics.MaurerMachine.Thms
import all Silmaril.Semantics.MaurerMachine.Regions.Thms
import all Silmaril.Semantics.MaurerMachine.Category.Defs
import all Silmaril.Semantics.MaurerMachine.Category.Thms
import all Silmaril.Semantics.MaurerMachine.Comparison.Defs
import all Silmaril.Semantics.MaurerMachine.Comparison.Thms
import all Silmaril.Semantics.MaurerMachine.Padding.Defs
import all Silmaril.Semantics.MaurerMachine.Padding.Thms
import all Silmaril.Proofs.Semantics.MaurerMachine.Regions
import all Silmaril.Proofs.Semantics.MaurerMachine.Checks
import all Silmaril.Proofs.Semantics.MaurerMachine.Composition
import all Silmaril.Proofs.Semantics.MaurerMachine.Category.Maps
import all Silmaril.Proofs.Semantics.MaurerMachine.Comparison.Extension
import Lean

/-! Transitive axiom check of the core headers and their proof modules. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Semantics.MaurerMachine).isPrefixOf owner ||
        (`Silmaril.Proofs.Semantics.MaurerMachine).isPrefixOf owner do continue
    for ax in ← collectAxioms n do
      unless permitted.contains ax do throwError "{n} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No Maurer machine declarations found"
  logInfo m!"Audited {count} declarations using {used.toList}"
