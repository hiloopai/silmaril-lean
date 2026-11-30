module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Thms
public meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw

public meta def auditAxioms : CommandElabM Unit := do
  for decl in [``iterBind_comparison, ``iterFixpoint_comparison, ``iterBind_parallelEquivalent,
      ``iterFixpoint_parallelEquivalent, ``Comparison.At.plug, ``Compares.parallelEquivalent,
      ``completed_of_equiv, ``iterBind_completed, ``iterFixpoint_completed, ``iterUniformity_completed] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"

run_cmd auditAxioms

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw
