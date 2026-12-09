module

import all Silmaril.Semantics.MaurerWP.Defs
import all Silmaril.Semantics.MaurerWP.Thms
import all Silmaril.Semantics.MaurerWP.Footprint.Defs
import all Silmaril.Semantics.MaurerWP.Footprint.Thms
import all Silmaril.Semantics.MaurerWP.Bridge.Defs
import all Silmaril.Semantics.MaurerWP.Bridge.Thms
import all Silmaril.Semantics.MaurerWP.Examples.Defs
import all Silmaril.Semantics.MaurerWP.Examples.Thms
import all Silmaril.Proofs.Semantics.MaurerWP.Basic
import all Silmaril.Proofs.Semantics.MaurerWP.Footprint
import all Silmaril.Proofs.Semantics.MaurerWP.Examples
import all Silmaril.Semantics.MaurerWP.Partial.Defs
import all Silmaril.Semantics.MaurerWP.Partial.Thms
import all Silmaril.Proofs.Semantics.MaurerWP.Partial
import Lean

open Silmaril.Semantics.MaurerWP.Examples

#guard smallCounter .inc 2 == some 3
#guard smallCounter .inc 3 == none
#guard smallCounter .reset 0 == none

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut checked : Nat := 0
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Semantics.MaurerWP).isPrefixOf owner ||
        (`Silmaril.Proofs.Semantics.MaurerWP).isPrefixOf owner do continue
    for ax in ← collectAxioms n do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{n} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No Maurer WP declarations found"
  logInfo m!"Audited {checked} Maurer WP declarations"
