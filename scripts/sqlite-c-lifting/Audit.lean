module

import all Silmaril.Compiler.C.CLifting.Views.Tests
import all Silmaril.Compiler.C.CLifting.Views.Thms
import all Silmaril.Compiler.C.CLifting.Views.Execution
import all Silmaril.Compiler.C.CLifting.Tests
import all Silmaril.Compiler.C.CLifting.Bridge.Thms
import all Silmaril.Compiler.C.CLifting.Thms
import all Silmaril.Compiler.C.CLifting.Validate
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check every declaration in the C lifting closure by module of origin,
including private proofs. Report all transitive axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let roots := [`Silmaril.Compiler.C.CLifting, `Silmaril.Proofs.Compiler.C.CLifting]
  let modules := env.header.moduleNames.filter (fun mod => roots.any (·.isPrefixOf mod))
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless modules.contains owner do continue
    seen := seen.insert owner
    for ax in ← collectAxioms name do
      unless [`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "{name} depends on {ax}"
      used := used.insert ax
    count := count + 1
  for mod in modules do
    unless seen.contains mod do throwError "No declarations checked in {mod}"
  logInfo m!"Checked {count} declarations in {modules.size} modules. Axioms {used.toList}."

open Silmaril.Compiler.C.CLifting

#print axioms Constant.sound
#print axioms Getter.sound
#print axioms Copy.sound
#print axioms LockWrapper.factor
#print axioms LockWrapper.sound
#print axioms enterUnsupported
#print axioms Signatures.enter_nominal
#print axioms queryLLVM
#print axioms Bridge.version
#print axioms Bridge.length
#print axioms Bridge.size
#print axioms Bridge.enter
#print axioms Views.Checked.void
#print axioms Views.size_layout
#print axioms Views.pair_spec
#print axioms Views.length_views
#print axioms Views.size_views
#print axioms Views.enter_views
#print axioms Views.length_fetched
#print axioms Views.size_fetched
#print axioms Views.enter_fetched
#print axioms Views.enter_mlir_sorts
#print axioms Views.length_mlir
#print axioms Views.size_mlir
#print axioms Views.enter_mlir
