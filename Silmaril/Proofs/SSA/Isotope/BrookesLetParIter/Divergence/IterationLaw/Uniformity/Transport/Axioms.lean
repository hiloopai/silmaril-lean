module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Transport.Thms
public meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Transport

public meta def auditAxioms : CommandElabM Unit := do
  let name := ``iterUniformity_mutuallySimulates
  let axioms ← collectAxioms name
  for axiomName in axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
      throwError "{name} transitively uses {axiomName}"
  logInfo m!"'{name}' depends on axioms: {axioms.toList}"

run_cmd auditAxioms

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Transport
