module

import all Silmaril.Semantics.MaurerSemantics.Defs
import all Silmaril.Semantics.MaurerSemantics.Machines.Defs
import all Silmaril.Semantics.MaurerSemantics.Machines.Thms
import all Silmaril.Semantics.MaurerSemantics.Thms
import all Silmaril.Proofs.Semantics.MaurerSemantics.Checks
import all Silmaril.Proofs.Semantics.MaurerSemantics.Denotation
import all Silmaril.Proofs.Semantics.MaurerSemantics.Execution
import all Silmaril.Proofs.Semantics.MaurerSemantics.Machines
import all Silmaril.Proofs.Semantics.MaurerSemantics.Rules
import Lean

/-! Transitive axiom check of the word and machine bridges, proofs and regressions. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Semantics.MaurerSemantics).isPrefixOf owner ||
        (`Silmaril.Proofs.Semantics.MaurerSemantics).isPrefixOf owner do continue
    for ax in ← collectAxioms n do
      unless permitted.contains ax do throwError "{n} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No Maurer semantics declarations found"
  logInfo m!"Audited {count} declarations using {used.toList}"
