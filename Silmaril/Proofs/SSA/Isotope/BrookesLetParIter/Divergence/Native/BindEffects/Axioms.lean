module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.BindEffects.Scheduler.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.BindEffects.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native.BindEffects

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [``compare_returning_bind, ``compares_bindOp, ``compares_bindPair,
      ``compares_bindCase, ``observations_of_compares] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
