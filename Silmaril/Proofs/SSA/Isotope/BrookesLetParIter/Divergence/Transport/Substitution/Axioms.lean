module

import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Regression
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.LetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Regression

run_cmd do
  for decl in [``SilentReturn, ``SilentReturn.noInfinite, ``SilentReturn.completed,
      ``SilentReturn.observationsLE, ``lower_pure,
      ``denote_bsubst, ``lower_bsubst_returning, ``completed_lower_bsubst,
      ``completed_lower_letBeta,
      ``parallel_identity_terminates, ``completed_beta_load_store, ``substitute_immediate,
      ``substitute_silent_dispatch, ``feedback_rejected_as_pure] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
