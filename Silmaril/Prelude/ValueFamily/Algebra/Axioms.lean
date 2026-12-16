module

import all Silmaril.Prelude.ValueFamily.Algebra.Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Audit the transitive axioms of the family algebra and its clients. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let root := `Silmaril.Prelude.ValueFamily.Algebra
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless root.isPrefixOf owner do continue
    seen := seen.insert owner
    count := count + 1
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} transitively uses {ax}"
  for part in [`Defs, `Maps, `Metadata, `Thms, `Equiv, `Category, `Examples] do
    unless seen.contains (root ++ part) do throwError "Missing module {root ++ part}"
  logInfo m!"Audited {count} family algebra declarations"
