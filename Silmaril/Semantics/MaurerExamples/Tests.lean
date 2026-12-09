module

import all Silmaril.Semantics.MaurerExamples.Thms
import all Silmaril.Semantics.MaurerExamples.Defs
import all Silmaril.Semantics.MaurerExamples.Bit.Defs
import all Silmaril.Semantics.MaurerExamples.Bit.Thms
import all Silmaril.Semantics.MaurerExamples.Bank.Defs
import all Silmaril.Semantics.MaurerExamples.Bank.Thms
import all Silmaril.Semantics.MaurerExamples.Storage.Defs
import all Silmaril.Semantics.MaurerExamples.Storage.Thms
import all Silmaril.Proofs.Semantics.MaurerExamples.Accumulate
import all Silmaril.Proofs.Semantics.MaurerExamples.Regions
import all Silmaril.Proofs.Semantics.MaurerExamples.Simulation
import all Silmaril.Proofs.Semantics.MaurerExamples.Storage
meta import Silmaril.Semantics.MaurerExamples.Bit.Defs
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Concrete reductions for the tutorial. The trace also checks the abstract reply interface. -/

namespace Silmaril.Semantics.MaurerExamples

#guard Bit.machine.replyDecide .flip (Bit.state false)

example : Bit.machine.replyDecide .flip (Bit.state false) = true := rfl

open Bank

private def start : State := state false (write (write zero 0 3) 1 2)

example : (regs (machine.run (accumulate 0 1 4) start)).val 1 = 14 := rfl

example : machine.replies (accumulate 0 1 4) start = [false, false, false, false, true] :=
  (accumulate_spec 0 1 4 (by decide) start).2

example : (regs (machine.run (accumulate 1 1 4) start)).val 1 = 32 := rfl

example : machine.replyDecide (.test 2) (state true zero) = false := rfl

example : (regs (machine.run [.load 1000000 7, .onFlag .flip] start)).val 1000000 = 7 := rfl

end Silmaril.Semantics.MaurerExamples

-- Check imported declarations by module of origin, including dependencies of the proof terms.
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut checked : Nat := 0
  let mut seen : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Semantics.MaurerExamples).isPrefixOf owner ||
        (`Silmaril.Proofs.Semantics.MaurerExamples).isPrefixOf owner do continue
    for ax in (← collectAxioms name) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
      seen := seen.insert ax
    checked := checked + 1
  if checked == 0 then throwError "No Maurer example declarations found"
  logInfo m!"Audited {checked} Maurer example declarations with transitive axioms {seen.toList}"
