module

import all Silmaril.Semantics.MaurerControl.Defs
import all Silmaril.Semantics.MaurerControl.Thms
import all Silmaril.Semantics.MaurerControl.Example.Defs
import all Silmaril.Semantics.MaurerControl.Example.Thms
import all Silmaril.Proofs.Semantics.MaurerControl.Basic
import all Silmaril.Proofs.Semantics.MaurerControl.Example
import Lean

/-! Transitive axiom check for the finite control theory and example. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Semantics.MaurerControl).isPrefixOf owner ||
        (`Silmaril.Proofs.Semantics.MaurerControl).isPrefixOf owner do continue
    for ax in ← collectAxioms n do
      unless permitted.contains ax do throwError "{n} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No Maurer control declarations found"
  logInfo m!"Audited {count} declarations using {used.toList}"
