module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Simulation.Thms
public meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Simulation

public meta def auditAxioms : CommandElabM Unit := do
  for name in [``Comparison.At.bilateral, ``Compares.mutuallySimulates,
      ``loop_bindLoop_comparison, ``loop_bindLoop_mutuallySimulates,
      ``loop_unfoldLoop_comparison, ``loop_unfoldLoop_mutuallySimulates] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{name} transitively uses {axiomName}"
    logInfo m!"'{name}' depends on axioms: {axioms.toList}"

run_cmd auditAxioms

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Simulation
