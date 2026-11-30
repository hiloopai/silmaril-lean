module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Scheduler.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
    ``codiagonal_schedulers,
    ``naturality_schedulers,
    ``Pointed.MutuallySimulates.observations,
    ``iterCodiagonal,
    ``iterNaturality,
    ``observations_of_simulates,
    ``iterCodiagonal_observations,
    ``iterNaturality_observations]
  for decl in declarations do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
