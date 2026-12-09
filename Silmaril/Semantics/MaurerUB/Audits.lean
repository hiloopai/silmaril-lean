module

import all Silmaril.Semantics.MaurerUB
import all Silmaril.Semantics.MaurerUB.Category.Defs
import all Silmaril.Semantics.MaurerUB.Category.Thms
import all Silmaril.Semantics.MaurerUB.Comparison.Defs
import all Silmaril.Semantics.MaurerUB.Comparison.Thms
import all Silmaril.Semantics.MaurerUB.Defs
import all Silmaril.Semantics.MaurerUB.Examples.Defs
import all Silmaril.Semantics.MaurerUB.Examples.Thms
import all Silmaril.Semantics.MaurerUB.Recovery.Defs
import all Silmaril.Semantics.MaurerUB.Recovery.Thms
import all Silmaril.Semantics.MaurerUB.Refinement.Defs
import all Silmaril.Semantics.MaurerUB.Refinement.Thms
import all Silmaril.Semantics.MaurerUB.Sink.Defs
import all Silmaril.Semantics.MaurerUB.Sink.Thms
import all Silmaril.Semantics.MaurerUB.Thms
import all Silmaril.Proofs.Semantics.MaurerUB.Basic
import all Silmaril.Proofs.Semantics.MaurerUB.Comparison
import all Silmaril.Proofs.Semantics.MaurerUB.Interpretation
import all Silmaril.Proofs.Semantics.MaurerUB.Maps
import all Silmaril.Proofs.Semantics.MaurerUB.Recovery
import all Silmaril.Proofs.Semantics.MaurerUB.Refinement
import all Silmaril.Proofs.Semantics.MaurerUB.Sink
import Lean

/-! Check the executable reply observations and the transitive axioms of
every declaration in this topic, including private proofs. -/

open Silmaril.Semantics.MaurerUB.Examples

local instance : DecidableEq machine.computer.B := inferInstanceAs (DecidableEq Bool)

#guard machine.replyDecide Action.signal ok == some false
#guard machine.replyDecide Action.signalAndCheckError ok == some true
#guard machine.replyDecide Action.clear ok == none

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Semantics.MaurerUB).isPrefixOf owner ||
        (`Silmaril.Proofs.Semantics.MaurerUB).isPrefixOf owner do continue
    for ax in ← collectAxioms n do
      unless permitted.contains ax do throwError "{n} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No Maurer UB declarations found"
  logInfo m!"Audited {count} declarations using {used.toList}"
