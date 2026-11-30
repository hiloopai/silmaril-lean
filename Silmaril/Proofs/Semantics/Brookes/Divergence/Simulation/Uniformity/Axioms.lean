module

import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Cleanup
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Semantics.Brookes.Divergence

run_cmd do
  for name in [``Machine.WeakSimulation.relMapForward, ``Machine.WeakSimulation.relMapBackward,
      ``Machine.RelSimulation.bind, ``Machine.RelSimulation.feedback,
      ``Machine.RelSimulation.iterateMachines, ``Machine.Bilateral.iterateMap,
      ``Machine.Bilateral.parallelEquivalent, ``Machine.Bilateral.bindIndexed,
      ``Machine.Bilateral.mapReturn_bindReturning] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{name} transitively uses {axiomName}"
    logInfo m!"'{name}' depends on axioms: {axioms.toList}"
