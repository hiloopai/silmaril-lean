module

import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Obstruction.Regression
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Obstruction.Checks
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence.Obstruction
open Silmaril.Isotope.BrookesLetParIter.Divergence.Obstruction.Regression

run_cmd do
  for decl in [``pure_lower_budget, ``pure_lower_no_infinite, ``native_pure_lower_no_infinite,
      ``completed_equiv, ``native_guard_rejects, ``parallel_guard_rejects, ``native_unit_eta,
      ``unit_eta_silent, ``unit_eta_completed] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
