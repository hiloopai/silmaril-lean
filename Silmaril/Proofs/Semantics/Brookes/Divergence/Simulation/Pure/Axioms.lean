module

import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Pure.Regression
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Semantics.Brookes.Divergence
open Silmaril.Semantics.Brookes.Divergence.Simulation.Pure.Regression

run_cmd do
  for declaration in [``Machine.WeakSimulation.pure_returning, ``two_initial_steps,
      ``parallel_observations] do
    let axioms ← collectAxioms declaration
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{declaration} transitively uses {axiomName}"
    logInfo m!"'{declaration}' depends on axioms: {axioms.toList}"
