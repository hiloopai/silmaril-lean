module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.ImportSmoke
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetParIter (get_envOf)

run_cmd do
  for decl in [``get_envOf, ``pullValue, ``Lowered.Simulates, ``Lowered.MutuallySimulates,
      ``Lowered.Simulates.observationsLE, ``Lowered.MutuallySimulates.observations,
      ``Lowered.SilentReturn.mutuallySimulates_returning, ``lower_bsubst_mutuallySimulates,
      ``lower_bsubst_mutuallySimulates_of, ``lower_bsubst_pullValue,
      ``lower_bsubst_pure, ``lower_letBeta_mutuallySimulates, ``lower_letBeta_pure] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
