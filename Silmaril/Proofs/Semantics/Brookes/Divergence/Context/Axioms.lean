module

import Silmaril.Semantics.Brookes.Divergence.Context.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Semantics.Brookes.Divergence

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
    ``Machine.ParallelRefines.observationsLE,
    ``Machine.ParallelRefines.refl,
    ``Machine.ParallelRefines.trans,
    ``Machine.ParallelRefines.par_left,
    ``Machine.ParallelRefines.par_right,
    ``Machine.ParallelRefines.parallel,
    ``Machine.ParallelEquivalent.parallel,
    ``Machine.isolated_observations_counterexample]
  for decl in declarations do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
