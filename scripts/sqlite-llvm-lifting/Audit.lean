module

import all Silmaril.Elf.Corpus.SqliteNativeCompilers.LLVMLifting.Thms
import all Silmaril.Machine.SQLite.LLVMLifting.Thms
import all Silmaril.SSA.SQLite.LLVMLifting.Thms
import all Silmaril.SSA.SQLite.LLVMLifting.Examples.Defs
import all Silmaril.SSA.SQLite.LLVMLifting.Iter.Defs
import all Silmaril.SSA.SQLite.LLVMLifting.Examples.Checks
import all Silmaril.SSA.SQLite.LLVMLifting.Tagged.Thms
import all Silmaril.SSA.SQLite.LLVMLifting.Tagged.Checks
import all Silmaril.SSA.SQLite.LLVMLifting.Tagged.MLIR
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom policy on every declaration owned by the
LLVM lifting modules, including generated proofs and private helpers. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let roots := [`Silmaril.SSA.SQLite.LLVMLifting, `Silmaril.Proofs.SSA.SQLite.LLVMLifting,
    `Silmaril.Machine.SQLite.LLVMLifting, `Silmaril.Proofs.Machine.SQLite.LLVMLifting,
    `Silmaril.Elf.Corpus.SqliteNativeCompilers.LLVMLifting]
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let mut used : NameSet := {}
  let mut owners : NameSet := {}
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    let some root := roots.find? (·.isPrefixOf owner) | continue
    owners := owners.insert root
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
      used := used.insert ax
    count := count + 1
  for root in roots do
    unless owners.contains root do throwError "No declarations checked under {root}"
  logInfo m!"Audited {count} SQLite LLVM declarations. Transitive axioms {used.toList}."
