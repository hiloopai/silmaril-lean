module

import all Silmaril.Dwarf.Frame.Recovery.Thms
import all Silmaril.Dwarf.Frame.Program.Thms
import all Silmaril.Dwarf.Frame.Grammar.Thms
import all Silmaril.Dwarf.Frame.Expression.Thms
import all Silmaril.Dwarf.Frame.Expression.Tests
import all Silmaril.Dwarf.Frame.Decoder.Thms
import all Silmaril.Dwarf.Frame.Encoding.Thms
import all Silmaril.Dwarf.Frame.Call.Thms
import all Silmaril.Dwarf.Frame.Call.Tests
import all Silmaril.Dwarf.Frame.Eh.Thms
import all Silmaril.Dwarf.Frame.Range.Thms
import all Silmaril.Dwarf.Frame.Leaf.Thms
import all Silmaril.Dwarf.Frame.Eh.Tests
import all Silmaril.Dwarf.Frame.Scalar.Thms
import all Silmaril.Dwarf.Frame.Scalar.Tests
import all Silmaril.Dwarf.Frame.Tests
import all Silmaril.Dwarf.Frame.Decoder.Tests
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! # Audit the decoded program, byte reader, proof modules and toy clients -/

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  for root in [`Silmaril.Dwarf.Frame, `Silmaril.Proofs.Dwarf.Frame] do
    let mut n : Nat := 0
    for (decl, _) in env.constants do
      let some i := env.getModuleIdxFor? decl | continue
      if root.isPrefixOf env.header.moduleNames[i.toNat]! then
        n := n + 1
        for ax in ← collectAxioms decl do
          unless [`propext, `Quot.sound, `Classical.choice].contains ax do
            throwError "Unapproved dependency of {decl} on {ax}"
    if n == 0 then throwError "Missing {root}"
    logInfo m!"Audited {n} declarations in {root}"
