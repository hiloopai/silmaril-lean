module

import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Generators.Schedules
public meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence.Generators

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Generators

public meta def auditAxioms : CommandElabM Unit := do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
    ``iterFixpoint_generated, ``iterFixpoint_writer_generated,
    ``folded_agrees, ``unfolded_agrees, ``writer_par_agrees,
    ``iterFixpoint_observations, ``iterFixpoint_writer_observations,
    ``acquire_blocks, ``writer_starves, ``writer_goes_first, ``writer_unblocks]
  let env ← getEnv
  for decl in declarations do
    unless env.contains decl do throwError "Missing audit declaration {decl}"
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"

run_cmd auditAxioms

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Generators
