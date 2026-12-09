module

import all Silmaril.Automata.MaurerInstitution.Bridge.Defs
import all Silmaril.Automata.MaurerInstitution.Bridge.Thms
import all Silmaril.Automata.MaurerInstitution.Defs
import all Silmaril.Automata.MaurerInstitution.Examples.Defs
import all Silmaril.Automata.MaurerInstitution.Examples.Thms
import all Silmaril.Automata.MaurerInstitution.Reasoning.Defs
import all Silmaril.Automata.MaurerInstitution.Reasoning.Thms
import all Silmaril.Automata.MaurerInstitution.Thms
import all Silmaril.Proofs.Automata.MaurerInstitution.Bridge
import all Silmaril.Proofs.Automata.MaurerInstitution.Reasoning
import all Silmaril.Proofs.Automata.MaurerInstitution.Words
import Lean

/-! Transitive axiom check of the institution headers, examples and their proof modules. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Automata.MaurerInstitution).isPrefixOf owner ||
        (`Silmaril.Proofs.Automata.MaurerInstitution).isPrefixOf owner do continue
    for ax in ← collectAxioms n do
      unless permitted.contains ax do throwError "{n} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No Maurer institution declarations found"
  logInfo m!"Audited {count} declarations using {used.toList}"
