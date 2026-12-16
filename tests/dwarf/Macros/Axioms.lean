module

meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Audit the entire macro client, including private proof declarations. -/

open Lean in
run_cmd do
  let env ← importModules #[{ module := `Silmaril.Dwarf.Macros.Checks }] {} (level := .private)
  withEnv env do
    for topic in [`Silmaril.Dwarf.Macros, `Silmaril.Proofs.Dwarf.Macros] do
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
