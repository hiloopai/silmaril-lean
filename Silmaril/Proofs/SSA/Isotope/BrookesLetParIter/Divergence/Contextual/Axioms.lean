module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Regression
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
    ``Lowered.MutuallySimulates.refl, ``Lowered.MutuallySimulates.of_eq,
    ``Lowered.MutuallySimulates.symm, ``Lowered.MutuallySimulates.trans,
    ``Lowered.MutuallySimulates.bind, ``Lowered.MutuallySimulates.parallel,
    ``Lowered.MutuallySimulates.iterateMachines, ``Lowered.MutuallySimulates.observations,
    ``LoweringCongruent.refl, ``LoweringCongruent.symm, ``LoweringCongruent.trans,
    ``LoweringCongruent.op, ``LoweringCongruent.let₁, ``LoweringCongruent.pair,
    ``LoweringCongruent.let₂, ``LoweringCongruent.inl, ``LoweringCongruent.inr,
    ``LoweringCongruent.case, ``LoweringCongruent.abort, ``LoweringCongruent.iter,
    ``LoweringCongruent.par, ``LoweringCongruent.observations,
    ``Contextual.Regression.productive_racing_feedback]
  for decl in declarations do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
