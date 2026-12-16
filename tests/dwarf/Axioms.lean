module

meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
Audit the same two roots as kernel replay. Loading at the private level
includes every transitive proof module and its non-exported declarations.
Use the public collector without initializing extensions or trusting a
stored list of dependencies. Run after building the two roots.
-/

open Lean in
run_cmd do
  let env ← importModules #[{ module := `Silmaril.Dwarf },
    { module := `Silmaril.Wasm.Tools.Dwarf.Wire.Thms }] {} (level := .private)
  withEnv env do
    for topic in [`Silmaril.Dwarf, `Silmaril.Proofs.Dwarf, `Silmaril.Wasm.Tools.Dwarf.Wire] do
      let mut count : Nat := 0
      for (name, _) in env.constants do
        let some i := env.getModuleIdxFor? name | continue
        unless topic.isPrefixOf env.header.moduleNames[i.toNat]! do continue
        for ax in ← collectAxioms name do
          unless [`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "{name} depends on {ax}"
        count := count + 1
      if count == 0 then throwError "No declarations found for {topic}"
      logInfo m!"Checked {count} declarations in {topic}"
