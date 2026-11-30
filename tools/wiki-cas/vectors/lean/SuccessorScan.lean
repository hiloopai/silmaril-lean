module

-- `import all` loads the private parts and theorem bodies of all four pinned modules.
import all Silmaril.Prototypes.Covalence.Hydrogen.SelfEdit
import all Silmaril.Prototypes.Covalence.Hydrogen.SelfEdit.Conservative
import all Silmaril.Prototypes.Covalence.Hydrogen.SelfEditTest
import all Silmaril.Prototypes.Covalence.Hydrogen.SelfEdit.ConservativeTest
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Probe only; not a Silmaril file. For every constant stored in each pinned module, collect its
axioms and fail if any depends on `sorryAx` or on an axiom outside the standard three. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods : Array Name := #[
    `Silmaril.Prototypes.Covalence.Hydrogen.SelfEdit,
    `Silmaril.Prototypes.Covalence.Hydrogen.SelfEdit.Conservative,
    `Silmaril.Prototypes.Covalence.Hydrogen.SelfEditTest,
    `Silmaril.Prototypes.Covalence.Hydrogen.SelfEdit.ConservativeTest]
  let standard : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "module {m} is not loaded"
    let names := env.header.moduleData[idx.toNat]!.constNames
    let mut used : Array Name := #[]
    let mut theorems : Nat := 0
    for n in names do
      if (env.find? n).any (·.isTheorem) then theorems := theorems + 1
      for a in ← liftCoreM (collectAxioms n) do
        if a == ``sorryAx then throwError "{n} depends on sorryAx"
        unless standard.contains a do throwError "{n} depends on non-standard axiom {a}"
        unless used.contains a do used := used.push a
    logInfo m!"scan {m}: {names.size} constants ({theorems} theorems), axioms used: {used}"
