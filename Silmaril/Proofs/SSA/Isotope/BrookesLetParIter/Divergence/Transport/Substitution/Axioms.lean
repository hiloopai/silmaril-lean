module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.LetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence

run_cmd do
  for decl in [``SilentReturn, ``SilentReturn.noInfinite, ``SilentReturn.completed,
      ``SilentReturn.observationsLE, ``lower_pure,
      ``denote_bsubst, ``lower_bsubst_returning, ``completed_lower_bsubst,
      ``completed_lower_letBeta] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
