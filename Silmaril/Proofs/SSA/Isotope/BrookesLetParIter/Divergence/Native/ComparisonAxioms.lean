module

import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.ComparisonRegression
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native.Regression

run_cmd do
  for decl in [``mutual_observations, ``mutual_refl, ``mutual_symm, ``mutual_trans, ``lowerNative_rename, ``pure_lowerNative_silentReturn, ``equivalent_letEta, ``equivalent_unitEta,
      ``equivalent_pairEta, ``equivalent_caseEta, ``equivalent_emptyInitial, ``equivalent_bindLet,
      ``equivalent_bindLetPair, ``equivalent_bindLetCase, ``mutual_bind,
      ``mutual_bind_assoc, ``mutual_bind_leftUnit, ``equivalent_pairBeta, ``equivalent_caseBetaL, ``equivalent_caseBetaR,
      ``lowerNative_bsubst, ``lowerNative_instantiate_silentReturn, ``lowerNative_instantiate,
      ``lowerNative_underBinder_instantiate,
      ``equivalent_letBeta, ``compares_of, ``compares_imported_of,
      ``imported_eta_equivalent,
      ``nested_cast_eta, ``nested_cast_bind, ``imported_cast_middle, ``nested_cast_beta,
      ``cast_beta_under_feedback, ``eta_preserves_silent] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
